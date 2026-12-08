//! Public routing model for the reviewed Launchy Holder Rewards guard on Starknet mainnet.

use derive_more::{Add, AddAssign, Sub, SubAssign};
use ruint::aliases::U256;
use starknet_types_core::felt::Felt;
use thiserror::Error;

use crate::chain::starknet::{
    STARKNET_MAX_SQRT_RATIO, STARKNET_MIN_SQRT_RATIO, StarknetConcentratedPool,
    StarknetConcentratedPoolKey, StarknetConcentratedPoolQuoteError,
    StarknetConcentratedPoolResources, StarknetConcentratedPoolState,
};
use crate::math::swap::is_price_increasing;
use crate::private;
use crate::quoting::pools::concentrated::TickSpacing;
use crate::quoting::pools::is_token1;
use crate::quoting::types::{Pool, Quote, QuoteParams};

pub const HOLDER_REWARDS_GUARD: Felt =
    Felt::from_hex_unwrap("0x3963838671c146c90df69e2c98ecb6c54ea6ec9c8610ebf4709c6809706ee0d");
pub const HOLDER_REWARDS_FEE: u128 = 3402823669209384634633746074317682114;
pub const HOLDER_REWARDS_TICK_SPACING: TickSpacing = TickSpacing(20_000);
pub const HOLDER_REWARDS_PROTECTION_SECONDS: u64 = 900;
/// Router `skip_ahead` that covers the entire Starknet tick range at spacing 20,000.
/// Use this on public hops so empty bitmap words do not introduce extra rounding steps.
pub const HOLDER_REWARDS_SKIP_AHEAD: u8 = 36;

const STRK: Felt =
    Felt::from_hex_unwrap("0x4718f5a0fc34cc1af16a1cdee98ffb20c31f5cd61d6ab07201858f4287c938d");
const ZEC: Felt =
    Felt::from_hex_unwrap("0x5ce53b9b68fb8e9ecab9283a96d97948914733fd6ed8d9a53a276a419497841");
const STRKBTC: Felt =
    Felt::from_hex_unwrap("0x787150e306e6eae6e3f79dea881770e8bbff2c1b8eb490f969669ee945b3135");

fn is_quote_asset(token: Felt) -> bool {
    token == STRK || token == ZEC || token == STRKBTC
}

/// Public swap model; the separate creator router's launch-transaction allowance is not modeled.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct HolderRewardsPool {
    concentrated: StarknetConcentratedPool,
    launched_token_is_token1: bool,
    protection_ends_at: u64,
    public_buy_cap: U256,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HolderRewardsMeta {
    /// Timestamp of the accepted Starknet snapshot, not wall time or a predicted block timestamp.
    pub accepted_block_timestamp: u64,
}

/// Additional call counts, not amounts charged or a fixed gas estimate. Writes within a reward
/// checkpoint depend on factory/token accounting which this pool does not simulate.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq, Hash, Add, AddAssign, Sub, SubAssign)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct HolderRewardsResources {
    pub concentrated: StarknetConcentratedPoolResources,
    /// Core calls the guard even for a swap that returns zero deltas.
    pub after_swap_calls: u32,
    /// The guard calls the factory when the actual quote-asset input delta is positive.
    pub reward_checkpoint_calls: u32,
    /// The guard runs its cap calculation on nonzero launched-token output before expiry.
    pub protected_buy_checks: u32,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy, Hash, Error)]
pub enum HolderRewardsConstructionError {
    #[error("pool key does not match the reviewed Holder Rewards guard, fee and tick spacing")]
    InvalidPoolConfig,
    #[error("expected the launched token paired with exactly one supported quote asset")]
    InvalidTokenPair,
    #[error("initial supply must be nonzero")]
    ZeroSupply,
    #[error("launch timestamp plus protection period overflows")]
    ExpiryOverflow,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy, Hash, Error)]
pub enum HolderRewardsQuoteError {
    #[error(transparent)]
    Core(#[from] StarknetConcentratedPoolQuoteError),
    #[error("launch buy cap exceeded")]
    BuyCapExceeded,
}

impl HolderRewardsPool {
    /// Wraps a concentrated snapshot and its canonical launch metadata. The caller must verify
    /// accepted SN_MAIN provenance (Core, guard/factory/template and launch record); a matching
    /// pool key alone does not prove registration or that the snapshot is canonical.
    pub fn new(
        concentrated: StarknetConcentratedPool,
        launched_token: Felt,
        initial_supply: U256,
        launch_block_timestamp: u64,
    ) -> Result<Self, HolderRewardsConstructionError> {
        let key = concentrated.key();
        if key.config.extension != HOLDER_REWARDS_GUARD
            || key.config.fee != HOLDER_REWARDS_FEE
            || key.config.pool_type_config != HOLDER_REWARDS_TICK_SPACING
        {
            return Err(HolderRewardsConstructionError::InvalidPoolConfig);
        }
        let launched_token_is_token1 = launched_token == key.token1;
        let valid_pair = (launched_token_is_token1 && is_quote_asset(key.token0))
            || (launched_token == key.token0 && is_quote_asset(key.token1));
        if launched_token == Felt::ZERO || is_quote_asset(launched_token) || !valid_pair {
            return Err(HolderRewardsConstructionError::InvalidTokenPair);
        }
        if initial_supply.is_zero() {
            return Err(HolderRewardsConstructionError::ZeroSupply);
        }
        let protection_ends_at = launch_block_timestamp
            .checked_add(HOLDER_REWARDS_PROTECTION_SECONDS)
            .ok_or(HolderRewardsConstructionError::ExpiryOverflow)?;
        Ok(Self {
            concentrated,
            launched_token_is_token1,
            protection_ends_at,
            // floor(supply * 200 / 10_000), without a wide multiplication.
            public_buy_cap: initial_supply / U256::from(50),
        })
    }

    pub fn public_buy_cap(&self) -> U256 {
        self.public_buy_cap
    }

    pub fn protection_ends_at(&self) -> u64 {
        self.protection_ends_at
    }
}

impl private::Sealed for HolderRewardsPool {}

impl Pool for HolderRewardsPool {
    type Address = Felt;
    type Fee = u128;
    type Resources = HolderRewardsResources;
    type State = StarknetConcentratedPoolState;
    type QuoteError = HolderRewardsQuoteError;
    type Meta = HolderRewardsMeta;
    type PoolTypeConfig = TickSpacing;

    fn key(&self) -> StarknetConcentratedPoolKey {
        self.concentrated.key()
    }

    fn state(&self) -> Self::State {
        self.concentrated.state()
    }

    fn has_liquidity(&self) -> bool {
        self.concentrated.has_liquidity()
    }

    fn max_tick_with_liquidity(&self) -> Option<i32> {
        self.concentrated.max_tick_with_liquidity()
    }

    fn min_tick_with_liquidity(&self) -> Option<i32> {
        self.concentrated.min_tick_with_liquidity()
    }

    fn is_path_dependent(&self) -> bool {
        // The cap is checked separately against each swap's own output.
        true
    }

    /// Returns actual Core fills; route builders requiring a full fill must check `consumed_amount`
    /// against the request and requote any merged hops. Use `state_after` to quote successive swaps
    /// at the same accepted snapshot time.
    fn quote(
        &self,
        params: QuoteParams<Felt, Self::State, Self::Meta>,
    ) -> Result<Quote<Self::Resources, Self::State>, Self::QuoteError> {
        let increasing = is_price_increasing(
            params.token_amount.amount,
            is_token1(&self.key(), params.token_amount.token)
                .map_err(StarknetConcentratedPoolQuoteError::from)?,
        );
        let price = params
            .override_state
            .unwrap_or_else(|| self.state())
            .sqrt_ratio;
        let limit = params.sqrt_ratio_limit.unwrap_or(if increasing {
            STARKNET_MAX_SQRT_RATIO
        } else {
            STARKNET_MIN_SQRT_RATIO
        });
        if (limit > price) != increasing
            || !(STARKNET_MIN_SQRT_RATIO..=STARKNET_MAX_SQRT_RATIO).contains(&limit)
        {
            return Err(StarknetConcentratedPoolQuoteError::InvalidSqrtRatioLimit.into());
        }

        let quote = self.concentrated.quote(QuoteParams {
            token_amount: params.token_amount,
            sqrt_ratio_limit: params.sqrt_ratio_limit,
            override_state: params.override_state,
            meta: (),
        })?;

        let is_buy = quote.is_price_increasing != self.launched_token_is_token1;
        let (output, input) = if params.token_amount.amount < 0 {
            (
                quote.consumed_amount.unsigned_abs(),
                quote.calculated_amount,
            )
        } else {
            (
                quote.calculated_amount,
                quote.consumed_amount.unsigned_abs(),
            )
        };
        let protected_buy =
            is_buy && output != 0 && params.meta.accepted_block_timestamp < self.protection_ends_at;
        if protected_buy && U256::from(output) > self.public_buy_cap {
            return Err(HolderRewardsQuoteError::BuyCapExceeded);
        }

        Ok(Quote {
            is_price_increasing: quote.is_price_increasing,
            consumed_amount: quote.consumed_amount,
            calculated_amount: quote.calculated_amount,
            execution_resources: HolderRewardsResources {
                concentrated: quote.execution_resources,
                after_swap_calls: 1,
                reward_checkpoint_calls: u32::from(is_buy && input != 0),
                protected_buy_checks: u32::from(protected_buy),
            },
            state_after: quote.state_after,
            fees_paid: quote.fees_paid,
            fees: quote.fees,
        })
    }
}
