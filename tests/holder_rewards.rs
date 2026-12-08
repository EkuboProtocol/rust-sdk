#![cfg(feature = "starknet")]

use ekubo_sdk::{
    U256,
    chain::starknet::{Starknet, StarknetConcentratedPool, StarknetConcentratedPoolState},
    math::{sqrt_ratio::SQRT_RATIO_ONE, tick::to_sqrt_ratio},
    quoting::{
        pools::holder_rewards::{
            HOLDER_REWARDS_FEE, HOLDER_REWARDS_GUARD, HOLDER_REWARDS_TICK_SPACING,
            HolderRewardsConstructionError, HolderRewardsMeta, HolderRewardsPool,
            HolderRewardsQuoteError,
        },
        types::{Pool, PoolConfig, PoolKey, QuoteParams, Tick, TokenAmount},
    },
};
use serde_json::Value;
use starknet_types_core::felt::Felt;

const CAP: i128 = 20_000_000_000_000_000_000_000_000;
const SUPPLY: u128 = CAP as u128 * 50;
const STRK: Felt =
    Felt::from_hex_unwrap("0x4718f5a0fc34cc1af16a1cdee98ffb20c31f5cd61d6ab07201858f4287c938d");
const STRKBTC: Felt =
    Felt::from_hex_unwrap("0x787150e306e6eae6e3f79dea881770e8bbff2c1b8eb490f969669ee945b3135");
const SWOLF: Felt =
    Felt::from_hex_unwrap("0x4fe8fb93f221f6112f4e2bb617e3d6ca6371998917d66f20a875878db2a2ca6");
const SWOLF_LAUNCH: u64 = 1_796_727_101;

fn core(
    token0: Felt,
    token1: Felt,
    price: U256,
    liquidity: i128,
    lower: i32,
    upper: i32,
) -> StarknetConcentratedPool {
    StarknetConcentratedPool::new(
        PoolKey {
            token0,
            token1,
            config: PoolConfig {
                fee: HOLDER_REWARDS_FEE,
                extension: HOLDER_REWARDS_GUARD,
                pool_type_config: HOLDER_REWARDS_TICK_SPACING,
            },
        },
        StarknetConcentratedPoolState {
            sqrt_ratio: price,
            liquidity: liquidity as u128,
            active_tick_index: (liquidity != 0).then_some(0),
        },
        if liquidity == 0 {
            vec![]
        } else {
            vec![
                Tick {
                    index: lower,
                    liquidity_delta: liquidity,
                },
                Tick {
                    index: upper,
                    liquidity_delta: -liquidity,
                },
            ]
        },
    )
    .unwrap()
}

fn params(
    token: Felt,
    amount: i128,
    time: u64,
) -> QuoteParams<Felt, StarknetConcentratedPoolState, HolderRewardsMeta> {
    QuoteParams {
        token_amount: TokenAmount { token, amount },
        sqrt_ratio_limit: None,
        override_state: None,
        meta: HolderRewardsMeta {
            accepted_block_timestamp: time,
        },
    }
}

fn text(value: &Value) -> &str {
    value.as_str().unwrap()
}
fn integer(value: &Value) -> i128 {
    text(value).parse().unwrap()
}
fn felt(value: &Value) -> Felt {
    Felt::from_hex(text(value)).unwrap()
}
fn hex(value: &Value) -> u128 {
    u128::from_str_radix(text(value).trim_start_matches("0x"), 16).unwrap()
}
fn rpc_deltas(result: &Value) -> [i128; 2] {
    let signed = |mag, sign| {
        let mag = hex(mag) as i128;
        if hex(sign) == 0 { mag } else { -mag }
    };
    [
        signed(&result[2], &result[3]),
        signed(&result[4], &result[5]),
    ]
}

fn fixture() -> Value {
    serde_json::from_str(include_str!("data/holder-rewards/mainnet.json")).unwrap()
}

#[test]
fn pinned_router_deltas_in_both_token_orders() {
    let fixture = fixture();
    for vector in fixture["sdk_quote_comparisons"].as_array().unwrap() {
        let case = text(&vector["case"]);
        let k = &vector["pool_key"];
        let s = &vector["pool_state"];
        let launched = felt(&vector["launch_token"]);
        let raw = core(
            felt(&k[0]),
            felt(&k[1]),
            text(&s["sqrt_price"]).parse().unwrap(),
            integer(&s["liquidity"]),
            s["lower"].as_i64().unwrap() as i32,
            s["upper"].as_i64().unwrap() as i32,
        );
        assert_eq!(
            u128::from_str_radix(text(&k[2]).trim_start_matches("0x"), 16).unwrap(),
            raw.key().config.fee
        );
        assert_eq!(felt(&k[4]), raw.key().config.extension);
        let spec = params(
            felt(&vector["specified_token"]),
            integer(&vector["specified"]),
            vector["timestamp"].as_u64().unwrap(),
        );
        let pool = HolderRewardsPool::new(
            raw,
            launched,
            U256::from(SUPPLY),
            vector["launch_timestamp"].as_u64().unwrap(),
        )
        .unwrap();
        let quote = pool.quote(spec);
        if !vector["router_error"].is_null() {
            assert_eq!(
                quote,
                Err(HolderRewardsQuoteError::BuyCapExceeded),
                "{case}"
            );
            continue;
        }
        let quote = quote.unwrap();
        let calc =
            i128::try_from(quote.calculated_amount).unwrap() * -spec.token_amount.amount.signum();
        let actual = if spec.token_amount.token == pool.key().token0 {
            [quote.consumed_amount, calc]
        } else {
            [calc, quote.consumed_amount]
        };
        let deltas = &vector["router_pool_deltas"];
        assert_eq!(actual, [integer(&deltas[0]), integer(&deltas[1])], "{case}");
    }
}

#[test]
fn pinned_token0_input_regression_and_adjacent_success() {
    let fixture = fixture();
    let v = &fixture["protected_exact_input_counterexample"];
    assert_eq!(v["block_number"], 19_179_903);
    let k = &v["pool"];
    let raw = core(
        felt(&k[0]),
        felt(&k[1]),
        text(&v["sqrt_ratio"]).parse().unwrap(),
        integer(&v["liquidity"]),
        v["lower"].as_i64().unwrap() as i32,
        v["upper"].as_i64().unwrap() as i32,
    );
    let launch = v["timestamp"].as_u64().unwrap();
    let pool = HolderRewardsPool::new(raw, felt(&v["token"]), U256::from(SUPPLY), launch).unwrap();
    let input = integer(&v["gross"]);
    let spec = params(STRK, input, launch);
    assert_eq!(integer(&v["sdk_actual_output"]), CAP - 377);
    assert_eq!(
        pool.quote(spec),
        Err(HolderRewardsQuoteError::BuyCapExceeded)
    );
    let mut expired = spec;
    expired.meta.accepted_block_timestamp = pool.protection_ends_at();
    assert_eq!(
        pool.quote(expired).unwrap().calculated_amount,
        integer(&v["formula_core_output"]) as u128
    );
    let quote = pool.quote(params(STRK, input - 1, launch)).unwrap();
    let result = &v["rpc_checks"]["ordinary-router-one-less-input"]["response"]["result"];
    assert_eq!(
        [quote.consumed_amount, -(quote.calculated_amount as i128)],
        rpc_deltas(result)
    );
}

#[test]
fn swolf_expiry_with_identical_core_state() {
    let f = fixture();
    let calls = &f["expiry_router_and_core_calls"];
    let before = &calls["price"]["before"]["response"]["result"];
    assert_eq!(*before, calls["price"]["after"]["response"]["result"]);
    let liq = &calls["liquidity"]["before"]["response"]["result"];
    assert_eq!(*liq, calls["liquidity"]["after"]["response"]["result"]);
    let price = (U256::from(hex(&before[1])) << 128) + U256::from(hex(&before[0]));
    let raw = core(
        STRK,
        SWOLF,
        price,
        hex(&liq[0]) as i128,
        -88_700_000,
        9_280_000,
    );
    let pool = HolderRewardsPool::new(raw, SWOLF, U256::from(SUPPLY), SWOLF_LAUNCH).unwrap();
    let expiry = pool.protection_ends_at();
    assert_eq!(f["expiry_headers"]["ends_at"], expiry);
    for name in [
        "buy-exact-in",
        "buy-exact-out-at-cap",
        "buy-exact-out-one-over",
        "sell-exact-in",
        "sell-exact-out",
    ] {
        let rpc_before = &calls[name]["before"];
        let rpc_after = &calls[name]["after"];
        let calldata = &rpc_before["request"]["params"][0]["calldata"];
        let token = felt(&calldata[10]);
        let amount = (hex(&calldata[11]) as i128) * if hex(&calldata[12]) == 0 { 1 } else { -1 };
        for (time, rpc) in [
            (expiry - 1, rpc_before),
            (expiry, rpc_after),
            (expiry + 1, rpc_after),
        ] {
            let quote = pool.quote(params(token, amount, time));
            if rpc["response"]["result"].is_null() {
                assert_eq!(
                    quote,
                    Err(HolderRewardsQuoteError::BuyCapExceeded),
                    "{name}, {time}"
                );
                continue;
            }
            let quote = quote.unwrap();
            let calc = (quote.calculated_amount as i128) * -amount.signum();
            let actual = if token == STRK {
                [quote.consumed_amount, calc]
            } else {
                [calc, quote.consumed_amount]
            };
            assert_eq!(
                actual,
                rpc_deltas(&rpc["response"]["result"]),
                "{name}, {time}"
            );
            assert_eq!(quote.consumed_amount, amount);
        }
    }
}

#[test]
fn cap_and_time_monotonicity_in_both_orders_with_resource_and_state_passthrough() {
    for (token0, token1, launched, quote_asset) in
        [(STRK, SWOLF, SWOLF, STRK), (SWOLF, STRKBTC, SWOLF, STRKBTC)]
    {
        let raw = core(
            token0,
            token1,
            SQRT_RATIO_ONE,
            1_000_000_000,
            -200_000,
            200_000,
        );
        let pool = HolderRewardsPool::new(raw.clone(), launched, U256::from(50_049), 100).unwrap();
        assert!(pool.is_path_dependent());
        assert_eq!(pool.public_buy_cap(), U256::from(1_000));
        let expiry = pool.protection_ends_at();
        for amount in [999, 1_000, 1_001] {
            assert_eq!(
                pool.quote(params(launched, -amount, expiry - 1)).is_ok(),
                amount <= 1_000
            );
            assert_eq!(
                pool.quote(params(launched, -amount, expiry))
                    .unwrap()
                    .consumed_amount,
                -amount
            );
            assert_eq!(
                pool.quote(params(launched, -amount, expiry + 1))
                    .unwrap()
                    .consumed_amount,
                -amount
            );
        }
        for (token, sign, buy) in [
            (quote_asset, 1, true),
            (launched, -1, true),
            (launched, 1, false),
            (quote_asset, -1, false),
        ] {
            for amount in [0, 1, 997, 1_001, 1_100, 50_000, 1_000_000_000] {
                let mut previous = None;
                for time in [expiry - 1, expiry, expiry + 1] {
                    let spec = params(token, amount * sign, time);
                    let base = raw
                        .quote(QuoteParams {
                            token_amount: spec.token_amount,
                            sqrt_ratio_limit: None,
                            override_state: None,
                            meta: (),
                        })
                        .unwrap();
                    let output = if sign > 0 {
                        base.calculated_amount
                    } else {
                        base.consumed_amount.unsigned_abs()
                    };
                    let protected = buy && output > 0 && time < expiry;
                    let actual = pool.quote(spec);
                    if protected && output > 1_000 {
                        assert_eq!(actual, Err(HolderRewardsQuoteError::BuyCapExceeded));
                        continue;
                    }
                    let actual = actual.unwrap();
                    if let Some(previous) = previous {
                        // The cap only rejects; ordinary fills and their costs do not change.
                        assert_eq!(actual.calculated_amount, previous);
                    }
                    previous = Some(actual.calculated_amount);
                    let input = if sign > 0 {
                        base.consumed_amount.unsigned_abs()
                    } else {
                        base.calculated_amount
                    };
                    assert_eq!(actual.execution_resources.after_swap_calls, 1);
                    assert_eq!(
                        actual.execution_resources.reward_checkpoint_calls,
                        u32::from(buy && input != 0)
                    );
                    assert_eq!(
                        actual.execution_resources.protected_buy_checks,
                        u32::from(protected)
                    );
                    assert_eq!(
                        actual.execution_resources.concentrated,
                        base.execution_resources
                    );
                    assert_eq!(actual.fees, base.fees);
                    assert_eq!(actual.fees_paid, base.fees_paid);
                    assert_eq!(actual.state_after, base.state_after);
                    assert_eq!(actual.consumed_amount, base.consumed_amount);
                }
            }
        }
        let first = pool.quote(params(launched, -1_000, expiry - 1)).unwrap();
        let mut second = params(launched, -1_000, expiry - 1);
        second.override_state = Some(first.state_after);
        assert_eq!(pool.quote(second).unwrap().consumed_amount, -1_000);
        assert_eq!(
            pool.quote(params(launched, -2_000, expiry - 1)),
            Err(HolderRewardsQuoteError::BuyCapExceeded)
        );
    }
}

#[test]
fn partial_fill_caps_actual_output_and_exhausts_liquidity() {
    let raw = core(STRK, SWOLF, SQRT_RATIO_ONE, 1_000_000, -20_000, 20_000);
    let pool = HolderRewardsPool::new(raw.clone(), SWOLF, U256::from(SUPPLY), 100).unwrap();
    let request = params(SWOLF, -1_000_000, 101);
    let partial = pool.quote(request).unwrap();
    let actual = partial.consumed_amount.unsigned_abs();
    assert!(actual > 0 && actual < request.token_amount.amount.unsigned_abs());
    assert_eq!(partial.state_after.liquidity, 0);
    assert_eq!(
        partial
            .execution_resources
            .concentrated
            .initialized_ticks_crossed,
        1
    );
    let at_cap = HolderRewardsPool::new(raw.clone(), SWOLF, U256::from(actual * 50), 100).unwrap();
    assert_eq!(at_cap.quote(request).unwrap(), partial);
    let over =
        HolderRewardsPool::new(raw.clone(), SWOLF, U256::from(actual * 50 - 1), 100).unwrap();
    assert_eq!(
        over.quote(request),
        Err(HolderRewardsQuoteError::BuyCapExceeded)
    );
    let mut limited = request;
    limited.sqrt_ratio_limit = Some(to_sqrt_ratio::<Starknet>(-20_000).unwrap());
    assert_eq!(
        at_cap.quote(limited).unwrap().consumed_amount,
        partial.consumed_amount
    );
    let empty = HolderRewardsPool::new(
        core(STRK, SWOLF, SQRT_RATIO_ONE, 0, 0, 0),
        SWOLF,
        U256::from(1),
        100,
    )
    .unwrap();
    assert!(!empty.has_liquidity());
    let empty = empty.quote(request).unwrap();
    assert_eq!(empty.consumed_amount, 0);
    assert_eq!(empty.calculated_amount, 0);
    assert_eq!(empty.execution_resources.reward_checkpoint_calls, 0);
    assert_eq!(empty.execution_resources.protected_buy_checks, 0);
}

#[test]
fn price_limits_use_the_override_price_and_core_direction_rule() {
    let raw = core(STRK, SWOLF, SQRT_RATIO_ONE, 1_000_000, -20_000, 20_000);
    let pool = HolderRewardsPool::new(raw, SWOLF, U256::from(SUPPLY), 100).unwrap();
    let first = pool.quote(params(SWOLF, 100, 101)).unwrap();
    let mut increasing = params(SWOLF, 100, 101);
    increasing.override_state = Some(first.state_after);
    increasing.sqrt_ratio_limit = Some(first.state_after.sqrt_ratio);
    assert!(matches!(
        pool.quote(increasing),
        Err(HolderRewardsQuoteError::Core(_))
    ));
    let mut decreasing = params(STRK, 100, 101);
    decreasing.override_state = increasing.override_state;
    decreasing.sqrt_ratio_limit = increasing.sqrt_ratio_limit;
    let quote = pool.quote(decreasing).unwrap();
    assert_eq!(quote.consumed_amount, 0);
    assert_eq!(quote.state_after, first.state_after);
    assert_eq!(quote.execution_resources.after_swap_calls, 1);
}

#[test]
fn validates_launch_metadata() {
    let raw = core(STRK, SWOLF, SQRT_RATIO_ONE, 100, -20_000, 20_000);
    assert_eq!(
        HolderRewardsPool::new(raw.clone(), STRK, U256::ONE, 0),
        Err(HolderRewardsConstructionError::InvalidTokenPair)
    );
    assert_eq!(
        HolderRewardsPool::new(raw.clone(), SWOLF, U256::ZERO, 0),
        Err(HolderRewardsConstructionError::ZeroSupply)
    );
    assert_eq!(
        HolderRewardsPool::new(raw.clone(), SWOLF, U256::ONE, u64::MAX),
        Err(HolderRewardsConstructionError::ExpiryOverflow)
    );
    let wide = HolderRewardsPool::new(raw, SWOLF, U256::MAX, 0).unwrap();
    assert_eq!(wide.public_buy_cap(), U256::MAX / U256::from(50));
}
