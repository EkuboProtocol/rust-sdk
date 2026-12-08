# SN_MAIN Holder Rewards reference calls

`mainnet.json` contains the pool state and signed router deltas in raw token units. The reference router is `0x4505a9f06f2bd639b6601f37a4dc0908bb70e8e0e0c34b1220827d64f4fc066`. The expiry and adjacent-input cases include the `starknet_call` requests, responses (revert stacks abbreviated), and accepted block hashes. No live RPC is needed to run `cargo test --features starknet --test holder_rewards`.

- At block 19,179,903, Tardigrade input `2038899666667410955915` produced a router cap revert. The old SDK predicted 377 units **below** the cap; full-precision Core math gives 1,843 units **above**. One raw input unit less returned `19999999999999999999992136` (7,864 below).
- SWOLF blocks 19,179,960 and 19,179,961 straddle expiry with the same liquidity and price. Buys and sells that filled before still return exactly the same deltas; the one-over-cap buy changes from a revert to a fill. The exact expiry second is a fixed-state test, not an observed block.
- The pinned adjacent-input and SWOLF expiry router calls were also replayed with `HOLDER_REWARDS_SKIP_AHEAD = 36`; every result or cap revert was unchanged.
- The strkBTC pool at block 19,189,011 has the opposite token order: exact output at the cap costs 235,250 quote units; requesting one more unit reverts. The SWOLF over-size sale returns a partial fill. The SDK preserves its actual consumed amount, not the requested amount.

## Extra execution work

Observed `starknet_traceTransaction` hook frames on SN_MAIN (protocol 0.14.4), STRK pool for `0x639761cfe78f861cd19368aa6f39daa2d238fdb77c6803c0695ad8717be8e86`, expiry `1796731662`. Match the invocation by the reviewed guard address, `after_swap` selector and Core `Swapped` deltas. These are inclusive **hook-frame L2 gas**, not transaction totals or token fees:

| Public swap | Block | Hook L2 gas | Of which nested factory checkpoint | Transaction |
| --- | ---: | ---: | ---: | --- |
| Protected buy | 19,182,136 | 2,522,620 | 2,012,790 | [trace](https://starkscan.co/tx/0x4b2f86017ec0724e12b3528f307fc1358da80f955658f6937dbe35af43d21d0) |
| Expired buy | 19,182,216 | 2,356,170 | 2,012,790 | [trace](https://starkscan.co/tx/0x256caaaee4fd692db4fe7d7755c8ae8f31d44d232a72a139076b96ca6f02776) |
| Protected sell | 19,181,628 | 240,000 | No checkpoint | [trace](https://starkscan.co/tx/0x36dbb2408cfe3aba19d87b1f9cb12440880320868bee44ac0e6842fdc281998) |
| Expired sell | 19,182,405 | 180,440 | No checkpoint | [trace](https://starkscan.co/tx/0x26a33f7a7fd51bfdfb78741a16e3d837c672940167e360df3fa88bee305defb) |

The buy traces used the same public locker, distinct from the initial-buy router. These are samples, not fixed costs or upper bounds: factory and token storage writes depend on accrued fees and reward state. Do not add the checkpoint gas twice. `HolderRewardsResources` counts the guard, checkpoint and public cap-check paths separately from the concentrated swap; `QuoteFees` charges only the Core fee.
