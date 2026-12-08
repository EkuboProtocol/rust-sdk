# Ekubo Rust SDK

[![Rust](https://github.com/EkuboProtocol/rust-sdk/actions/workflows/rust.yml/badge.svg)](https://github.com/EkuboProtocol/rust-sdk/actions/workflows/rust.yml)

Contains code primarily for computing quotes from Ekubo pools, and other math for the Ekubo protocol.

## Starknet Holder Rewards

Enable `starknet` to use `HolderRewardsPool` with a `StarknetConcentratedPool` and a canonical Launchy launch record. The caller verifies the chain, Core, guard/factory/template and launch provenance before construction; the SDK validates the pool key but cannot authenticate a snapshot.

```rust,ignore
use ekubo_sdk::quoting::{
    pools::holder_rewards::{HolderRewardsMeta, HolderRewardsPool, HOLDER_REWARDS_SKIP_AHEAD},
    types::{Pool, QuoteParams, TokenAmount},
};

let pool = HolderRewardsPool::new(core_pool, launched_token, initial_supply, launch_timestamp)?;
let quote = pool.quote(QuoteParams {
    token_amount: TokenAmount { token: quote_asset, amount: gross_input },
    sqrt_ratio_limit: None,
    override_state: None,
    meta: HolderRewardsMeta { accepted_block_timestamp },
})?;
assert_eq!(quote.consumed_amount, gross_input); // Require a full fill for this route.
let next_state = quote.state_after; // Use as override_state on a subsequent hop.
let skip_ahead = HOLDER_REWARDS_SKIP_AHEAD; // Use on the public router hop.
```

Use the timestamp of the accepted graph snapshot, not an estimate of the next block. The 2% limit applies per executed swap, so check the actual final hop amount after combining splits. Quotes return actual Core fills, which may be partial. Rewards do not add a token fee; use the resource counters and [mainnet trace samples](tests/data/holder-rewards/README.md) to estimate the extra execution work.

Starknet swap steps now use Core's full-precision token0-input rounding across all SDK pool models that delegate to those steps. EVM rounding is unchanged.
