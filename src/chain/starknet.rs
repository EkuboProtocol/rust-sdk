use alloc::vec;
use num_traits::{ToPrimitive as _, Zero as _};
use ruint::aliases::U256;
use starknet_types_core::felt::Felt;
use thiserror::Error;

use crate::chain::Chain;
use crate::private;
use crate::quoting::pools::concentrated::{
    ConcentratedPool, ConcentratedPoolConfig, ConcentratedPoolConstructionError,
    ConcentratedPoolKey, ConcentratedPoolQuoteError, ConcentratedPoolResources,
    ConcentratedPoolState, ConcentratedPoolTypeConfig, TickSpacing,
};
use crate::quoting::pools::limit_order::{
    LimitOrderPool, LimitOrderPoolConfig, LimitOrderPoolConstructionError, LimitOrderPoolKey,
    LimitOrderPoolResources, LimitOrderPoolState, LimitOrderStandalonePoolResources,
};
use crate::quoting::pools::oracle::{
    OraclePool, OraclePoolConfig, OraclePoolConstructionError, OraclePoolKey, OraclePoolResources,
    OraclePoolState, OraclePoolTypeConfig, OracleStandalonePoolResources,
};
use crate::quoting::pools::spline::{
    SplinePool, SplinePoolConfig, SplinePoolKey, SplinePoolQuoteError, SplinePoolResources,
    SplinePoolState,
};
use crate::quoting::pools::twamm::{
    TwammPool, TwammPoolConfig, TwammPoolConstructionError, TwammPoolKey, TwammPoolQuoteError,
    TwammPoolResources, TwammPoolState, TwammPoolTypeConfig, TwammStandalonePoolResources,
};
use crate::quoting::types::{PoolConfig, PoolKey, Tick, TokenAmount};

pub type StarknetConcentratedPool = ConcentratedPool<Starknet>;
pub type StarknetConcentratedPoolConstructionError = ConcentratedPoolConstructionError;
pub type StarknetConcentratedPoolConfig = ConcentratedPoolConfig<Starknet>;
pub type StarknetConcentratedPoolKey = ConcentratedPoolKey<Starknet>;
pub type StarknetConcentratedPoolQuoteError = ConcentratedPoolQuoteError;
pub type StarknetConcentratedPoolResources = ConcentratedPoolResources;
pub type StarknetConcentratedPoolState = ConcentratedPoolState;
pub type StarknetConcentratedPoolTypeConfig = ConcentratedPoolTypeConfig;

pub use crate::quoting::pools::holder_rewards::{
    HolderRewardsConstructionError as StarknetHolderRewardsPoolConstructionError,
    HolderRewardsMeta as StarknetHolderRewardsMeta, HolderRewardsPool as StarknetHolderRewardsPool,
    HolderRewardsQuoteError as StarknetHolderRewardsPoolQuoteError,
    HolderRewardsResources as StarknetHolderRewardsPoolResources,
};

pub type StarknetLimitOrderPool = LimitOrderPool;
pub type StarknetLimitOrderPoolConstructionError = LimitOrderPoolConstructionError;
pub type StarknetLimitOrderPoolConfig = LimitOrderPoolConfig;
pub type StarknetLimitOrderPoolKey = LimitOrderPoolKey;
pub type StarknetLimitOrderPoolQuoteError = ConcentratedPoolQuoteError;
pub type StarknetLimitOrderPoolResources = LimitOrderPoolResources;
pub type StarknetLimitOrderStandalonePoolResources = LimitOrderStandalonePoolResources;
pub type StarknetLimitOrderPoolState = LimitOrderPoolState;

pub type StarknetOraclePool = OraclePool<Starknet>;
pub type StarknetOraclePoolConstructionError =
    OraclePoolConstructionError<FullRangePoolConstructionError>;
pub type StarknetOraclePoolConfig = OraclePoolConfig<Starknet>;
pub type StarknetOraclePoolKey = OraclePoolKey<Starknet>;
pub type StarknetOraclePoolQuoteError = ConcentratedPoolQuoteError;
pub type StarknetOraclePoolResources = OraclePoolResources<ConcentratedPoolResources>;
pub type StarknetOracleStandalonePoolResources = OracleStandalonePoolResources;
pub type StarknetOraclePoolState = OraclePoolState<ConcentratedPoolState>;
pub type StarknetOraclePoolTypeConfig = OraclePoolTypeConfig<Starknet>;

pub type StarknetSplinePool = SplinePool;
pub type StarknetSplinePoolConstructionError = ConcentratedPoolConstructionError;
pub type StarknetSplinePoolConfig = SplinePoolConfig;
pub type StarknetSplinePoolKey = SplinePoolKey;
pub type StarknetSplinePoolResources = SplinePoolResources;
pub type StarknetSplinePoolState = SplinePoolState;
pub type StarknetSplinePoolQuoteError = SplinePoolQuoteError;

pub type StarknetTwammPool = TwammPool<Starknet>;
pub type StarknetTwammPoolConstructionError =
    TwammPoolConstructionError<FullRangePoolConstructionError>;
pub type StarknetTwammPoolConfig = TwammPoolConfig<Starknet>;
pub type StarknetTwammPoolKey = TwammPoolKey<Starknet>;
pub type StarknetTwammPoolQuoteError = TwammPoolQuoteError<ConcentratedPoolQuoteError>;
pub type StarknetTwammPoolResources = TwammPoolResources<ConcentratedPoolResources>;
pub type StarknetTwammStandalonePoolResources = TwammStandalonePoolResources;
pub type StarknetTwammPoolState = TwammPoolState<ConcentratedPoolState>;
pub type StarknetTwammPoolTypeConfig = TwammPoolTypeConfig<Starknet>;

pub const STARKNET_MAX_TICK_SPACING: TickSpacing = TickSpacing(354892);

pub const STARKNET_MIN_TICK: i32 = -88722883;
pub const STARKNET_MAX_TICK: i32 = 88722883;
pub const STARKNET_MIN_TICK_AT_MAX_TICK_SPACING: i32 = -88368108;
pub const STARKNET_MAX_TICK_AT_MAX_TICK_SPACING: i32 = 88368108;

pub const STARKNET_MIN_SQRT_RATIO: U256 = U256::from_limbs([4363438787445, 1, 0, 0]);
pub const STARKNET_MAX_SQRT_RATIO: U256 = U256::from_limbs([
    17632034473660873000,
    8013356184008655433,
    18446739710271796309,
    0,
]);
pub const STARKNET_MIN_SQRT_RATIO_AT_MAX_TICK_SPACING: U256 =
    U256::from_limbs([3580400339970425059, 1, 0, 0]);
pub const STARKNET_MAX_SQRT_RATIO_AT_MAX_TICK_SPACING: U256 = U256::from_limbs([
    6538062197914670769,
    14200015713685041661,
    15448319606494512814,
    0,
]);

pub const STARKNET_FEE_DENOMINATOR: U256 = U256::from_limbs([0, 0, 1, 0]);
pub const STARKNET_FEE_BITS: u8 = 128;

/// Chain implementation for Starknet.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct Starknet;

/// Pool config alias for Starknet.
pub type StarknetPoolConfig =
    PoolConfig<<Starknet as Chain>::Address, <Starknet as Chain>::Fee, TickSpacing>;
/// Pool key alias for Starknet.
pub type StarknetPoolKey =
    PoolKey<<Starknet as Chain>::Address, <Starknet as Chain>::Fee, TickSpacing>;
/// Pool type config alias for Starknet.
pub type StarknetPoolTypeConfig = TickSpacing;
/// Token amount alias for EVM.
pub type StarknetTokenAmount = TokenAmount<<Starknet as Chain>::Address>;

/// Errors constructing a Starknet full range pool from inputs.
#[derive(Debug, PartialEq, Eq, Clone, Copy, Hash, Error)]
pub enum FullRangePoolConstructionError {
    #[error("concentrated pool error")]
    ConcentratedPoolConstructionError(#[from] ConcentratedPoolConstructionError),
    #[error("active liquidity does not fit into signed integer")]
    ActiveLiquidityDoesNotFitSignedInteger,
}

impl Chain for Starknet {
    type Fee = u128;

    type FullRangePool = ConcentratedPool<Self>;
    type FullRangePoolConstructionError = FullRangePoolConstructionError;

    fn max_tick_spacing() -> TickSpacing {
        STARKNET_MAX_TICK_SPACING
    }

    fn min_tick() -> i32 {
        STARKNET_MIN_TICK
    }

    fn max_tick() -> i32 {
        STARKNET_MAX_TICK
    }

    fn min_sqrt_ratio() -> U256 {
        STARKNET_MIN_SQRT_RATIO
    }

    fn max_sqrt_ratio() -> U256 {
        STARKNET_MAX_SQRT_RATIO
    }

    fn min_sqrt_ratio_full_range() -> U256 {
        STARKNET_MIN_SQRT_RATIO_AT_MAX_TICK_SPACING
    }

    fn max_sqrt_ratio_full_range() -> U256 {
        STARKNET_MAX_SQRT_RATIO_AT_MAX_TICK_SPACING
    }

    fn adjust_sqrt_ratio_precision(sqrt_ratio: U256) -> U256 {
        sqrt_ratio
    }

    fn round_sqrt_ratio(sqrt_ratio: U256, _round_up: bool) -> U256 {
        sqrt_ratio
    }

    fn next_sqrt_ratio_from_amount0(
        sqrt_ratio: U256,
        liquidity: u128,
        amount: i128,
    ) -> Result<U256, crate::math::sqrt_ratio::PriceMathError> {
        crate::math::sqrt_ratio::starknet_next_sqrt_ratio_from_amount0(
            sqrt_ratio, liquidity, amount,
        )
    }

    fn fee_denominator() -> U256 {
        STARKNET_FEE_DENOMINATOR
    }

    fn fee_bits() -> u8 {
        STARKNET_FEE_BITS
    }

    fn new_full_range_pool(
        token0: Self::Address,
        token1: Self::Address,
        fee: Self::Fee,
        extension: Self::Address,
        sqrt_ratio: U256,
        active_liquidity: u128,
    ) -> Result<Self::FullRangePool, Self::FullRangePoolConstructionError> {
        let signed_liquidity = active_liquidity
            .to_i128()
            .ok_or(FullRangePoolConstructionError::ActiveLiquidityDoesNotFitSignedInteger)?;

        let (active_tick_index, sorted_ticks, liquidity) = if active_liquidity.is_zero() {
            (None, vec![], 0)
        } else {
            let (active_tick_index, liquidity) =
                if sqrt_ratio < STARKNET_MIN_SQRT_RATIO_AT_MAX_TICK_SPACING {
                    (None, 0)
                } else if sqrt_ratio <= STARKNET_MAX_SQRT_RATIO_AT_MAX_TICK_SPACING {
                    (Some(0), active_liquidity)
                } else {
                    (Some(1), 0)
                };
            (
                active_tick_index,
                vec![
                    Tick {
                        index: STARKNET_MIN_TICK_AT_MAX_TICK_SPACING,
                        liquidity_delta: signed_liquidity,
                    },
                    Tick {
                        index: STARKNET_MAX_TICK_AT_MAX_TICK_SPACING,
                        liquidity_delta: -signed_liquidity,
                    },
                ],
                liquidity,
            )
        };

        let config: StarknetPoolConfig = PoolConfig {
            fee,
            pool_type_config: STARKNET_MAX_TICK_SPACING,
            extension,
        };

        ConcentratedPool::new(
            PoolKey {
                token0,
                token1,
                config,
            },
            ConcentratedPoolState {
                sqrt_ratio,
                liquidity,
                active_tick_index,
            },
            sorted_ticks,
        )
        .map_err(FullRangePoolConstructionError::ConcentratedPoolConstructionError)
    }

    type Address = Felt;

    fn real_last_virtual_order_execution_time(
        _block_timestamp: u64,
        last_execution_time: u64,
    ) -> u64 {
        // We store the untruncated u64 on Starknet
        last_execution_time
    }
}

impl private::Sealed for Starknet {}

#[cfg(test)]
mod tests {
    use crate::chain::tests::ChainTest;

    use super::*;

    impl ChainTest for Starknet {
        fn zero_address() -> Self::Address {
            Felt::ZERO
        }

        fn one_address() -> Self::Address {
            Felt::ONE
        }
    }
}
