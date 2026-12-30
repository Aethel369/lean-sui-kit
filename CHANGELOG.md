# Changelog

## 0.50.0

* **Verified `.mv` container, CF/borrow type checker, Move struct/generic/ability/PTB verifier, and extended compiler**
  * `Spec/MoveContainer.lean`: verified model of the canonical Sui Move v7 emitted module container (magic
    `A1 1C EB 0B`, version `07 00 00 05`, ULEB table count, section directory with offsets/sizes, tables,
    trailing self-handle). `serializeContainer`/`deserializeContainer` with general theorem
    `deserializeContainer_serializeContainer : deserializeContainer (serializeContainer m) = some m`
    (axioms `[propext, Quot.sound]`). Concrete byte-equality checks against real `Move.Format.serialize`:
    `add` 137 B, `sub` 137 B, `guard` 144 B, `notional` 153 B, `fundingDelta` 180 B, `constants` 182 B,
    each decoding back to the original `Ins` body. TCB: byte-compat with leansui `Move.Format.serialize`
    is executable-checked, not a theorem over its internals; metadata/friends/enums/generics/multiple objects/etc.
    not in the container subset; directory offsets parsed but not bounds-enforced.
  * `Spec/MoveTypeCheckCF.lean`: verified annotation/label-based type checker with locals, branches and a
    borrow/reference fragment (`Spec.CF`): `AbsState`, `MatchAbs`, `stepAbs`, `brCheck`, `check`,
    `step_sound`, `exec_sound`, `check_sound`, `check_no_abort`, `check_no_local_error`; rejects
    `mutBorrowLoc` after `immBorrow`, `copyLoc` of `bal`, `copyLoc` after `moveLoc`; checks `addProgram`.
    TCB: annotations supplied (no fixpoint inference), conservative type-occurrence borrow release, no
    structs/generics/abilities/PTB, refs copyable per machine, no termination guarantee (fuel error allowed).
  * `Spec/MoveVerifier.lean`: verified model of structs/generics/abilities/visibility/PTB resource checks
    (`Spec.MoveVerifier`): `Abilities`, `MTy`, `GenericParam`, `StructDef`, `FunctionDef`, `Module`,
    `Program`, `checkStruct`, `checkFunction`, `checkProgram`, `checkCall`, `checkArg`, PTB operations
    `ptbSplit`/`ptbMerge`/`ptbTransfer`/`ptbShare`/`ptbFreeze`/`ptbMoveCall`/`ptbStep`/`ptbRun`;
    soundness theorems `checkArgsWith_sound`, `checkCall_sound`, `checkInstr_sound`, `runInstrs_sound`,
    `checkStruct_sound`, `checkFunction_sound`, `checkProgram_sound`, `ptb*_sound`, `ptbRun_sound`
    preserving total value and object-id uniqueness. Axioms `[propext, Quot.sound]` (PTB includes
    `Classical.choice`). TCB: abstract IR, no full borrow/NLL, control-flow join typing, full
    local/stack inference or real `.mv`/PTB runtime/gas/digests/consensus versions.
  * `Spec/Compiler.lean` extended:
    - typed `TTy := u64 | u128`, `TExpr`, `compileT`, `evalT` with `castU64ToU128`/`castU128ToU64`,
      `const128`, checked `add/sub/mul/div` for both widths; `compileT_sound` against `Spec.exec`;
    - locals `LExpr` with de Bruijn variables, `letE`, `moveVar`, `stLoc`/`copyLoc`/`moveLoc` slot allocation,
      `evalL` (moved/uninit `0x20003`) and `compileL_sound`;
    - calls via verified compile-time inlining: `FExpr`/`FDef`, `compileF`/`evalF`, fresh param slots,
      `compileF_sound` (`doublePlusOne(20)=41`); recursive calls bounded by fuel; pure `u64` functions only.
* `lake build` = 104 jobs, 0 errors, 0 warnings; `lskTool test` 20/20 + market.mv PASS.
  Axioms `MoveContainer.deserializeContainer_serializeContainer` `[propext, Quot.sound]`; CF/compiler
  main theorems `[propext, Classical.choice, Quot.sound]`.

## 0.49.0

* **Formal bytecode codec, fragment type checker and expanded Lean→Move compiler**:
  * `Spec/MoveCodec.lean`: verified byte-level serializer/decoder for the `Spec.Ins` subset using real
    Move opcodes/encodings (`LdU64` 0x06 + 8-byte LE, `LdU128` 0x32 + 16-byte LE, ULEB128 indices/targets,
    v7 `LdU64 c; Abort` collapse). General roundtrip theorems:
    `decodeIns_encodeIns`, `decodeIns_append_encode`, `decodeBody_encodeBody`,
    `arithBody_roundtrip`, `compileArith_roundtrip`. TCB boundary: full `.mv` container
    (`Move.Format.serialize/deserialize` tables/metadata/constant pool) remains leansui-trusted/tested;
    codec documents `ldConst128` inlining and branch offset remapping not proved against `MoveEmit`.
  * `Spec/MoveTypeCheck.lean`: verified stack/type checker for the branch-free `Spec.Ins` fragment
    (`Ty := u64 | u128 | bool`; `typeStep`, `runType`, `typeCheck`, `U64Code`), with progress/preservation
    `typeStep_sound`, `typed_step_cons`, `exec_typed_aux`, `typeCheck_sound`,
    `typeCheck_no_stack_error` (no stack/type errors `.moveAbort 0x20002/3/5/0xff` unless explicit) and
    `U64Code.typeCheck_ok`. Not a full Move verifier (no locals/structs/generics/abilities/borrow checker/
    visibility/control-flow join typing/framework calls/PTB runtime).
  * `Spec/Compiler.lean` expanded source language:
    - `Expr.div` checked `u64` division (`7/2=3`, `7/0 -> arithmeticOverflow`);
    - `BExpr := tt | ff | lt | le | gt | ge | eq | beq | not` with `compileB`/`evalB` and
      `compileB_sound_ok/overflow/sound`;
    - `CExpr := expr | ite` with `compileC (base)` absolute branch targets (`brFalse`/`branch`),
      path-sensitive `CSound`/`compileC_sound` (untaken-branch overflow ignored), concrete branch examples.
  * `Spec/CompilerEmit.lean`: end-to-end self-test now covers arithmetic (incl. `div`), `BExpr`, `CExpr`
    branches, `MoveCodec` roundtrip and `MoveTypeCheck` typechecking: `CompilerEmit self-test: OK (15 checks)`.
* `lake build` = 98 jobs, 0 errors, 0 warnings; `lskTool test` 20/20 + market.mv PASS. Axioms of
  `compile_sound`, `compileB_sound`, `compileC_sound`, `MoveCodec.decodeBody_encodeBody`,
  `MoveCodec.decodeIns_encodeIns`, `typeCheck_sound`, `typeCheck_no_stack_error` →
  `[propext, Classical.choice, Quot.sound]`.

## 0.48.0

* **Verified Lean→Move-bytecode compiler pilot**:
  * `Spec/Compiler.lean`: source `Expr := const | add | sub | mul`; `compile : Expr → List Ins` emits
    MoveVM `ldU64`/`add`/`sub`/`mul`; `eval : Expr → Option UInt64` matches Move checked arithmetic
    (overflow → `none`). General machine-checked soundness against `Spec.exec`:
    `compile_sound_ok`, `compile_sound_overflow`, `compile_sound`,
    `compile_sound_exec_ok`, `compile_sound_exec_overflow` (axioms `[propext, Classical.choice, Quot.sound]`),
    plus concrete `2+3=5` and overflow checks.
  * `Spec/MoveEmit.lean`: real Sui Move v7 `.mv` serializer for `List Spec.Ins` bodies via
    `Move.Format.serialize`/`deserialize`: `emitModuleNamed`, `emitBytesNamed`, `moveEmitResolveProgram`,
    `moveEmitRoundtrip`, `moveEmitSpecRoundtrip`, `moveEmitSelfTest`. Supports arithmetic, locals, refs,
    constants, branches, aborts (v7 `LdU64 c; Abort`) and remaps branch targets; framework/pack arms error.
    `moveEmitSelfTest` = 12 roundtrip checks; `sui move disassemble` accepts emitted `.mv` modules.
  * `Spec/CompilerEmit.lean`: end-to-end Lean expression → `compile` → `emitBytes` → `decodeBytes` →
    `resolveProgram` check (`CompilerEmit self-test: OK (6 checks)`), including a nested expression and
    overflowing `u64::MAX` multiplication.
* `lake build` = 94 jobs, 0 errors, 0 warnings; `lskTool test` 20/20 + market.mv PASS.
  TCB boundary: compiler soundness is formal against `Spec.exec`; `.mv` serialization relies on the
  trusted leansui codec and is validated by executable roundtrip checks plus Sui disassembler acceptance
  (not yet a serialized-byte theorem or full Move type-verifier proof).

## 0.47.0

* Closed the remaining conditional entry theorems and consolidated the module bundle:
  * `Spec/Liquidate.lean`: `liqMulSafe`/`liqMmrSafe`/`liqMul100Safe`, overflow-aware `liqAfterCalc`
    in bytecode order (checked `notional*mmrBps` → abort 10 → checked `notional*100`), new
    `liq_mmr_overflow` (pc 86, 9 steps) and `liq_mul100_overflow` (pc 105, 3 steps);
    `liquidate_exec` now has **no** `hmulMMR`/`hmul100` hypotheses.
  * `Spec/Perps.lean`: honest `closeModel` mirroring `callPriceChecked` (abort 3/2) → `accrueModel`
    → `settleCloseModel`; `close_exec` is now unconditional (no `hp`/`hts`/`hage`/`hacc`/`s'`).
  * `Spec/Withdraw.lean`: `withdrawProgram` moved to `Spec/Perps.lean` (breaks the import cycle);
    `Spec/MarketModule.lean` now imports `Spec.Withdraw`, carries the `withdraw_exec` field directly
    (replacing `withdraw_tramos`), and `MarketModuleRefines` has no conditional entry fields.
  * `Spec/MarketWithdraw.lean`: `MarketModuleRefinesFull` is a compatibility abbreviation of the full
    `MarketModuleRefines`; witness/membership theorems preserved.
  * `Spec/FrameExec.lean`: `liquidate_frame_exec` uses the unconditional `liquidate_exec`.
* `lake build` = 88 jobs, 0 errors, 0 warnings; `lskTool test` 20/20 + market.mv PASS (39 bodies,
  withdraw 172/172). Axioms of `close_exec`, `liquidate_exec`, `market_module_refines`,
  `market_module_refines_full`, `market_module_withdraw_included` → `[propext, Classical.choice, Quot.sound]`.

## 0.46.0

* Closed the FrameSide/CallSide gap completely (overflow-aware summary arms):
  * `Spec/U128.lean` / `Spec/PerpsDefs.lean`: `mulU128`, `fundingOwedStep`/`fundingDeltaStep` with
    `fundingOwedSafe`/`fundingDeltaSafe` and ok/err lemmas.
  * `Spec/MoveVM.lean`: `.callFundingOwed` and `.callFundingDelta` arms now execute the exact bytecode
    `u128` Mul overflow checks and abort `.arithmeticOverflow` when they do not fit.
  * `Spec/Perps.lean`: overflow execution lemmas `fundingOwed_exec_overflow` / `fundingDelta_exec_overflow`
    and updated `accrueModel`/`accrue_exec`; all legacy tramo proofs adapted.
  * Entry models/proofs updated honestly with the `fundingOwedSafe`/overflow branch:
    `Spec.Open.lean` (`opAfterFlip`, `open_owed_*`), `Spec.Liquidate.lean` (`liqAfterAcc`, `liq_calc_overflow`),
    `Spec.SettleClose.lean` (`calc_ok`, `calc_overflow`), `Spec.Withdraw.lean` (`withdrawModel`,
    `withdraw_ledger_*`), `Spec.MarketRuntime.lean` (side-condition fields removed).
  * Frames: `Spec/FrameMath.lean`, `CallFrames.lean`, `FrameGeneral.lean`, `FrameAccrueTerm.lean`,
    `FrameSide.lean`, `FrameExec.lean` now have unconditional frame equivalences;
    `callSide_universal : CallSide code m` for all code/m, and
    `frameExec_simulates (code m fuel)` has **no** `CallSide`/`SafeCall` hypothesis.
* `lake build` = 88 jobs, 0 errors, 0 warnings; `lake exe lskTool test` 20/20 + market.mv PASS (39 bodies,
  withdraw 172/172). Axioms: `frameExec_simulates`, `callSide_universal`, `open_exec`, `liquidate_exec`,
  `withdraw_exec` → `[propext, Classical.choice, Quot.sound]`.

## 0.45.0

* `Spec/FrameSide.lean` (new, in `defaultTargets`): analysis and maximal discharge of `CallSide`.
  * `MulCheck a b := a ≠ 0 → U128.div (U128.mul a b) a = b`; `mulCheck_iff_fits : MulCheck a b ↔ a.val*b.val < 2^128`.
  * Unconditional discharge: `pnl_hov_uncond`, `notional_hov_uncond`, `fundingDelta_h1_uncond` (u64×u64 products
    always fit in u128), and full payloads for pnl/equity/fundingRate/priceChecked/accrue/settleClose;
    `priceChecked` generalized to arbitrary `m.feed` via `getD`.
  * `SafeCall code m` keeps only the two genuinely partial checks: `fundingOwed` (`size * (acc - entry)`) and
    `fundingDelta`'s second product (`(price*rate) * elapsed`); `callSide_of_safe : SafeCall code m → CallSide code m`.
  * `not_callSide_universal`: explicit oversize `fundingOwed` state showing `CallSide` is not universal.
  * `frameExec_simulates_of_safe` corollary using `SafeCall` along reachable states.
* `lake build` = 88 jobs, 0 errors, 0 warnings; axioms of `callSide_of_safe`, `frameExec_simulates_of_safe`,
  `not_callSide_universal` → `[propext, Classical.choice, Quot.sound]`.
  Remaining mathematical gap: summary `callFundingOwed`/`callFundingDelta` arms ignore u128 Mul overflow while the
  callee aborts; closing it completely requires making those summary arms overflow-aware and updating the
  affected entry models.

## 0.44.0

* Layer 6 nested frame semantics: new `Spec/FrameExec.lean` (in `defaultTargets`):
  * `CallerFrame` / `FrameState` / `frameStep` / `frameExec`: real call-frame stack; on the nine local-call
    instructions pushes a caller frame and executes the callee program with its own fuel, on `ret` splices the
    callee result through `returnTo` and resumes the caller at `retPc = caller.pc + 1`; nested calls supported.
  * `frameMeasure` / `frameStep_yield_lt` termination; `frameExec_simulates` / `frameExec_simulates_state`:
    simulation against summary `Spec.exec` under `CallSide` (which packages the `FrameGeneral` local-call
    equivalences along reachable states); `frameExec_of_exec_ok` / `_err`.
  * End-to-end corollaries `open_frame_exec`, `liquidate_frame_exec`, `withdraw_frame_exec`,
    `settleClose_frame_exec`.
  * `Spec/MarketRuntime.lean`: unconditional `accrue` coverage via `FrameAccrueTerm`
    (`market_runtime_accrue_unconditional`), arbitrary-pc `CallArmCoverageAt` / `call_arms_covered_at`
    (`frameFor_callAccrue_total_at`), `runtime_composition` extended, exported names retained.
* `lake build` = 86 jobs, 0 errors, 0 warnings; `lake exe lskTool test` 20/20 plus the market.mv check.
  Axioms: `frameExec_simulates`, `open_frame_exec`, `call_arms_covered_at` → `[propext, Classical.choice,
  Quot.sound]`. Honest gap: `frameExec_simulates` carries `CallSide` along reachable states (arithmetic/stack
  side conditions of local-call frames are not discharged globally yet).

## 0.43.0

* Closure of Layer-4/6 gaps:
  * `Spec/FrameAccrueTerm.lean` (new): `accrue_terminates` (when `accrueModel = .ok s'`, `exec accrueProgram 90`
    returns `.ok r` with `r.mkt = s'`, `pc = 89`; model errors give the same `.err`), and unconditional
    `frame_callAccrue_total` / `frameFor_callAccrue_total`; no extra termination hypothesis.
  * `Spec/FrameGeneral.lean` (new): generalized arbitrary-code/arbitrary-pc call-frame equivalences
    `frameFor_call*_at` (`code[m.pc]? = some .callX`) for all 9 local calls, plus `frameFor_at_covers`.
  * `Spec/MarketWithdraw.lean` (new): `MarketModuleRefinesFull` extending `MarketModuleRefines` with
    `withdraw_exec`; `market_module_refines_full`, `market_module_withdraw_included`.
  * `Spec/PerpsDecode.lean`: `withdraw` now compared as a full 172-instruction body against `withdrawProgram`
    (39 full bodies; `resolveWithdrawTramos` removed); `checkMarketProgramsFile`.
  * `bin/LskMain.lean`: `lskTool test` runs the best-effort `perps::market` bytecode check (`LSK_PERPS_MV` or
    default path; `PASS`/`FAIL`/`SKIP`), preserving the 20/20 model checks.
* `lake build` = 84 jobs, 0 errors, 0 warnings; `lake exe lskTool test`:
  `PASS perps::market market.mv: perps::market (39 functions): 39 bodies equal their Spec literals; withdraw: 172/172 instructions equal withdrawProgram` and `20/20 checks passed`.

## 0.42.0

* `Spec/Withdraw.lean` (new, in `defaultTargets`): **`withdraw_exec` closed end-to-end** over the full
  172-instruction `withdrawProgram`, composing the six existing tramo theorems. New `withdrawInit` (18 locals,
  feed/now/market/account/presence) and `withdrawModel` covering: `amount = 0` (abort 1), price 0/stale
  (abort 3/2), `accrueModel` result, absent account (abort 5), `owed < collateral` (abort 6), `amount ≤ free`
  (abort 6), optional leverage guard with the exact u128 `Mul` overflow check (derived from
  `U128.div_mul_ofU64_of_ne`, no extra hypothesis; abort 12), vault `coin::take` branch (abort `0x2000b` if
  `amount > vault`), account collateral/funding-entry update, `Withdrawn` event and return. `withdraw_exec`:
  every `.ok (s', a')` yields `pc = 171`, stack `[.coin amount]`, exact final market/account and
  `acctPresent = true`; every `.error e` yields `.err e`.
* `Spec/PerpsDecode.lean`: `withdraw` is now compared as a full 172-instruction body against
  `withdrawProgram` in `marketProgramPairs` (`checkMarketPrograms`); the six slice checks
  (`resolveWithdrawTramos`) were removed. Real check output:
  `OK perps::market (39 functions): 39 bodies equal their Spec literals; withdraw: 172/172 instructions equal withdrawProgram`.
  New `checkMarketProgramsFile` returns the result message; `checkMarketFile` prints it.
* `bin/LskMain.lean` (`lskTool test`): `import Spec.PerpsDecode` and a best-effort check of the compiled
  `perps::market` module at `LSK_PERPS_MV` or `/home/aethel117/lean-sui-perps/Move/build/perps/bytecode_modules/market.mv`
  (`PASS`/`FAIL` line; `SKIP` when the file is absent, exit code unaffected by absence; existing 20/20 checks kept).
* `lake build` = 78 jobs, 0 errors, 0 warnings; `lake exe lskTool test` 20/20. Axioms of `withdraw_exec`:
  `[propext, Classical.choice, Quot.sound]`. Gap noted in 0.41.0 is closed.

## 0.41.0

* Layer 6 module composition: new `Spec/MarketModule.lean`, `Spec/PerpsDecode.lean`,
  `Spec/MarketRuntime.lean` and aggregator `Spec/Market.lean` (in `defaultTargets`).
  * `MarketModule`: `MarketEntry` (all entry points, helpers and views), `MarketEntry.name` / `.program` /
    `.program_length`, `MarketModuleRefines` witness `market_module_refines` bundling the existing `*_exec`
    theorems (`new_market`, `open`, `close`, `settle_close`, `liquidate`, `deposit`, `add_liquidity`,
    `remove_liquidity`, `poke`, `set_paused`, `set_price`, `new_feed`), plus references to the Layer-4 frame and
    Layer-5 framework theorem inventories. Note: `withdraw` has no single end-to-end theorem yet; its six tramo
    literals/theorems are reconstructed/recorded and `withdrawProgram` is included in the inventory.
  * `PerpsDecode`: full decoder from compiled `market.mv` to `Spec.Ins` (locals/refs, arithmetic/compare/casts,
    branches, constants, Pack/Unpack, local/framework calls, field-handle mapping to kit indices) with
    `checkMarketPrograms` and `checkMarketFile`. Checked against the real
    `~/lean-sui-perps/Move/build/perps/bytecode_modules/market.mv`:
    `OK perps::market (39 functions): 38 bodies equal their Spec literals; withdraw equals its 6 tramo slices`.
  * `MarketRuntime`: `RuntimeCoverage`/`runtimeCoverage`, `CallArmCoverage`/`call_arms_covered` (all 9 local
    calls via `CallFrames`), `FrameworkArmCoverage`/`framework_arms_covered` (all 25 framework arms via
    `Framework`), `all_ins_classified`, and `market_programs_runtime_covered` /
    `marketProgramLiterals_covered` for every concrete and parameterized program literal.
* `lake build` = 76 jobs, 0 errors, 0 warnings. Axioms: `market_module_refines` →
  `[propext, Classical.choice, Quot.sound]`; `market_programs_runtime_covered` and
  `MarketEntry.program_length` → `[propext]`.

## 0.40.0

* Layer 5 Sui framework specs: new `Spec/FrameworkBalance.lean`, `Spec/FrameworkTable.lean`,
  `Spec/FrameworkHost.lean` and aggregator `Spec/Framework.lean` (in `defaultTargets`).
  * Balance/coin: `BalSplitFieldSpec`, `BalValueFieldSpec`, `BalJoinFieldSpec`, `BalSplitSpec`, `BalJoinSpec`,
    `BalValueSpec`, `BalZeroSpec`, `CoinValueSpec`, `CoinIntoBalanceSpec`, `CoinFromBalanceSpec`,
    `CoinTakeFieldSpec` with implementation theorems `balance_split_field_impl`, `balance_value_field_impl`,
    `balance_join_field_impl`, `balance_split_impl`, `balance_join_impl`, `balance_value_impl`,
    `balance_zero_impl`, `coin_value_impl`, `coin_into_balance_impl`, `coin_from_balance_impl`,
    `coin_take_impl`, `coin_take_liq_impl` (abort `0x2000b` / `.arithmeticOverflow`).
  * Table: `tableContainsSpec`, `tableBorrowSpec`, `tableBorrowMutSpec`, `tableAddSpec`, `tableNewSpec` with
    `table_contains_impl`, `table_borrow_impl`, `table_borrow_mut_impl`, `table_add_impl`, `table_new_impl`
    (abort `0x20005` for absent borrow, `0x20002` stack shape).
  * Host/objects/events/transfer: `clockTimestampSpec`, `txContextSenderSpec`, `objectIdMarketSpec`,
    `objectIdFeedSpec`, `objectNewSpec`, `objectDeleteSpec`, `eventEmitClosedSpec`, `shareMarketSpec`,
    `shareFeedSpec` and their `*_impl` theorems.
* `lake build` = 68 jobs, 0 errors, 0 warnings; `lake exe lskTool test` 20/20. Axioms of the implementation
  theorems checked: `[propext, Classical.choice, Quot.sound]`.

## 0.39.0

* Layer 4 call frames: new `Spec/FramePriceAccrue.lean`, `Spec/FrameMath.lean`,
  `Spec/FrameSettle.lean` and `Spec/CallFrames.lean`. For every local-call instruction of `Spec.MoveVM`
  (`callPnl`, `callEquity`, `callFundingRate`, `callFundingOwed`, `callFundingDelta`, `callNotional`,
  `callPriceChecked`, `callAccrue`, `callSettleClose`), `frameFor` builds a `CallFrame` holding the actual callee
  bytecode program, fuel and entry state; `CallFrame.run` executes it with `Spec.exec` and splices the result into
  the caller. The `frameFor_call*` theorems prove that running the frame matches the summary `step` (`.ok m'` ↔
  `.yield m'`, and identical errors) from the `frame_call*` callee-equivalence lemmas derived from `Spec.Perps` and
  `Spec.SettleClose` (`priceChecked_exec`, `accrue_exec`, `pnl_exec`, `equity_exec`, `fundingRate_exec`,
  `fundingOwed_exec`, `fundingDelta_exec`, `notional_exec`, `settleClose_exec`).
  `Spec.CallFrames` is in `defaultTargets`; `lake build` = 60 jobs, 0 warnings. The `accrue` frame equivalence is
  conditional on termination of `accrueProgram` (its `.ok` branch in `accrue_exec` states only a conditional).

## 0.38.0

* Machine (`Spec/MoveVM.lean`): new instruction `packOpened` (6-field `Opened` event: market ID, who, size,
  is_long, entry_price, collateral; top = collateral) and `AccountState.write` support for field 1 (`is_long`, `.bool`).
* `Spec/Open.lean` (new, in `defaultTargets`): **`open` (310 instructions) refined end-to-end**:
  `openProgram` (length checked = 310), `openInit`, `openModel` and the `OpenRun`/`OpenExec` relations, with the
  stage model `opAfterFlip`/`opNewSize`/`opEntryCalc`/`opFeeStage`/`opFeeGuard`/`opFeeBranch`/`opSizeTail`.
  Final theorem `open_exec` (unconditional):
  `OpenExec (openInit …) (openModel …)` — every `.ok` yields `pc = 309`, stack `[]`, the final `MarketState` and
  the updated `Account`; every `.error` is an `.err`. Covered branches: paused (abort 11), size 0 (abort 1),
  size > max_size (abort 7), price 0/stale (abort 3/2), `accrueModel` error, account absent (abort 5),
  flip guard (abort 14), `owed < collateral` (abort 6), new_size overflow/max_size, entry computation
  (`rec.size = 0 → price` else weighted average in u128 with add/div checks), notional/fee u128 checks, fee guard,
  leverage guard (abort 12), fee > 0 vault→insurance split/join with overflow and insufficient-balance
  (`0x2000b`), long/short size add overflow, account field writes (size, is_long, entry_price, collateral,
  funding_entry), `Opened` event and `Ret`.
* `lake build` = 52 jobs, 0 warnings (Open 190 s); `lake build lskTool` = 51 jobs, 0 warnings;
  `lake exe lskTool test` 20/20. Axioms of `open_exec`: `[propext, Classical.choice, Quot.sound]`.

## 0.37.0

* `Spec/Liquidate.lean` (in `defaultTargets`): **`liquidate` (290 instructions) refined end-to-end**:
  `liquidateProgram` / `liquidate_init` / `liquidateModel` decomposed into the stage defs `liqFinal`,
  `liqRestStage`, `liqJoinModel`, `liqPayStage`, `liqGainStage`, `liqAfterCalc`, `liqAfterAcc`, and
  `liquidateModel`; end-to-end theorem `liquidate_exec`:
  `LiqExec (liquidateInit …) (liquidateModel …)` (every `.ok` yields `pc = 289`, stack `[.coin payout]`, the final
  `MarketState` and the zeroed `Account`; every `.error` is an `.err`). Tramos proved: `price_checked`/`accrue`/
  account presence (abort 3/2/accrue err/abort 5), `size > 0` (abort 13), `acc_now`, `owed`/`equity`/`notional`,
  the MMR guard `equity*10000 < notional*mmr_bps` (abort 10), `raw_bounty = notional*100/10000` and
  `bounty = min(equity, raw_bounty)`, `gain`/`loss` (`pnl_of`), `vault.split(collateral)` (abort `0x2000b`),
  `liquidity.split(gain)`/`join` with the `gain > 0` guard (abort 8, overflow) and the `collateral + gain` overflow,
  `debit = loss + owed`, `pay = min(settle, debit)` (`liq_pay_settle`/`liq_pay_debit`), `pay > 0` liquidity join
  (`balSplit`/`balJoinField 8`), `rest = settle - bounty` (underflow) and `rest > 0` insurance join
  (`balJoinField 10`), long/short size decrement overflow, account zeroing via `borrow_mut` + `WriteRef`
  (`size/entry_price/collateral/funding_entry`, `is_long` kept), `coin::from_balance`, `Liquidated` event
  (`packClosed`/`emitClosed`) and `Ret`. Arithmetic hypotheses are the two VM `u128` multiplication checks
  (`notional * mmr_bps` and `notional * 100`); `equity * 10000` is discharged by `U128.div_mul_ofU64_of_ne`.
* Fixes found during the refinement: the literal of instruction 224 is `balance::split` (`balSplit`, not
  `balSplitField 10`), and the model's payout is `bounty` (what is left in `settle` after the `rest` join), not
  `settle - bounty`.
* `lake build` = 50 jobs, 0 warnings (Spec.Liquidate 139 s); `lake build lskTool` = 51 jobs, 0 warnings;
  `lake exe lskTool test` 20/20. Axioms of `liquidate_exec`: `[propext, Classical.choice, Quot.sound]`.

## 0.36.0

* Machine (`Spec/MoveVM.lean`): new instructions `balZero` (pushes `.bal 0`), `tableNew` (pops `.ctxRef` →
  `.table`), `packMarket` (packs the 18 `Market` fields into `.marketVal (s : MarketState)`), `packMarketCreated`
  (6-field `MarketCreated` event), `shareMarket` (`.marketVal s` becomes the current `M.mkt`); new operands
  `.marketVal (s : MarketState)` and `.table`; `immBorrowLoc` on `.marketVal` yields `.marketRef`.
* `Spec/NewMarket.lean` (new, in `defaultTargets`): **`new_market` (99 instructions) refined end-to-end**:
  `newMarketProgram` / `new_market_exec` against `newMarketModel` — guards `1 ≤ max_leverage`, `max_size > 0`,
  `mmr_bps < 10000`, `open_fee_bps ≤ 1000`, `funding_bps ≤ 10000` (all abort 9), the u128 product guard
  `mmr_bps * max_leverage < 10000` (with the `Mul` overflow check by `U128.div_mul_ofU64_of_ne` and the `mmr = 0`
  short-circuit), `object::new`, `sender`, three `balance::zero`, the 18-field `Pack Market`, `MarketCreated` event,
  `transfer::share_object`; returns the constructed `MarketState` (`lp_supply/long/short/funding = 0`,
  `last_funding_ms = now`, the five parameters, `paused = false`) at `pc = 98`.
* `lake build` = 48 jobs, 0 warnings (NewMarket 48 s, Perps 583 s, SettleClose 86 s); `lake build lskTool` =
  51 jobs, 0 warnings; `lake exe lskTool test` 20/20. Axioms of `new_market_exec`:
  `[propext, Classical.choice, Quot.sound]`.

## 0.35.0

* Machine (`Spec/MoveVM.lean`): new instructions `unpackLpShare` (unpacks `.lpVal shares` into `shares`, market
  address, UID), `objectDelete` (drops a UID), `coinTakeLiq` (`coin::take<SUI>` on `Market.liquidity`, Spec field 8).
* `Spec/RemoveLiquidity.lean` (new, in `defaultTargets`): **`remove_liquidity` (95 instructions) refined
  end-to-end**: `removeLiquidityProgram` / `remove_liquidity_exec` against `removeLiquidityModel` —
  `Unpack LpShare`, market id equality via the abstract bit `M.senderIsAdmin` (parameter `rightMarket`: false →
  abort 15), guards `shares > 0` and `shares ≤ lp_supply` (abort 9), `total = liquidity.value()`, payout
  `shares * total / lp_supply` in u128 (`mul` overflow check by `U128.div_mul_ofU64_of_ne`, div-by-zero
  `lp_supply = 0` unreachable after the guard but modeled as `arithmeticOverflow`), `payout ≤ total` guard (abort 8),
  `lp_supply -= shares`, `coin::take` on liquidity (`payout ≤ liquidity`), UID delete, `LiquidityRemoved` event,
  returns `[.coin payout]` at `pc = 94`.
* `lake build` = 46 jobs, 0 warnings (RemoveLiquidity 46 s, Perps 693 s, SettleClose 120 s); `lake build lskTool`
  = 51 jobs, 0 warnings; `lake exe lskTool test` 20/20. Axioms of `remove_liquidity_exec`:
  `[propext, Classical.choice, Quot.sound]`.

## 0.34.0

* Machine (`Spec/MoveVM.lean`): new instructions `packLiquidityAdded` (packs `market, who, amount, shares` to
  `.event`) and `packLpShare` (packs `id, market, shares` to `.lpVal shares`); new operand `lpVal (shares : UInt64)`.
* `Spec/AddLiquidity.lean` (new, in `defaultTargets`): **`add_liquidity` (84 instructions) refined end-to-end**,
  unconditional: `addLiquidityProgram` / `add_liquidity_exec` against `addLiquidityModel` —
  `coin::value`, `amount > 0` (abort 1), `liquidity` value, `lp_supply == 0` branch (`shares = amount` vs
  `amount * lp_supply / liquidity` via u128 `cast`/`mul`/`div`/`castU64`, with `div`-by-zero →
  `arithmeticOverflow` and the `Mul` overflow check discharged by `U128.div_mul_ofU64_of_ne`), `shares > 0`
  (abort 1), `liquidity` join (overflow → `arithmeticOverflow`), `lp_supply += shares` (overflow → `arithmeticOverflow`),
  `LiquidityAdded` event, `object::new` + `Pack LpShare`; returns `[.lpVal shares]`, `pc = 83`.
* `lake build` = 44 jobs, 0 warnings (Perps 644 s, SettleClose 120 s); `lake build lskTool` = 51 jobs, 0 warnings;
  `lake exe lskTool test` 20/20. Axioms of `add_liquidity_exec`: `[propext, Classical.choice, Quot.sound]`.

## 0.33.0

* Machine (`Spec/MoveVM.lean`): new instructions `coinValue` (consumes `&Coin<SUI>` → `u64`), `coinIntoBalance`
  (`coin amt` → `bal amt`), `packAccount` (packs `size,is_long,entry_price,collateral,funding_entry` into
  `.acctNew`), `tableAdd` (installs `.acctNew` into the accounts table, sets `acct`/`acctPresent`); new operands
  `coinRef`/`acctNew`; `immBorrowLoc` on `.coin` yields a `coinRef`.
* `Spec/Deposit.lean` (new, in `defaultTargets`): **`deposit` (61 instructions) refined end-to-end**, unconditional:
  `depositProgram` / `deposit_exec` against `depositModel` — `coin::value`, `amount > 0` (abort 1), `sender`,
  `table::contains`; present account: `borrow_mut`, collateral `Add` (overflow → `arithmeticOverflow`),
  `writeRef`; absent account: `Pack Account`, `table::add`; `vault` join via `coin::into_balance` +
  `balance::join` (overflow → `arithmeticOverflow`), `object::id<Market>`, `Pack Deposited`,
  `event::emit`; final state sets `mkt.vault`, `acct`, `acctPresent = true`, `pc = 60`, empty stack.
* `lakefile.toml`: `Spec.Deposit` added to `defaultTargets`. `lake build` = 42 jobs, 0 warnings (Perps 429 s,
  SettleClose 87 s); `lake build lskTool` = 51 jobs, 0 warnings; `lake exe lskTool test` 20/20.
  Axioms of `deposit_exec`: `[propext, Classical.choice, Quot.sound]`.

## 0.32.0

* Machine (`Spec/MoveVM.lean`): `MarketState` gains `lpSupply` (12), `mmrBps` (13), `maxSize` (14) and `paused`
  (15 bool) with `read`/`write` arms (plus `read 16 = .addr` for the abstract `admin`); `M` gains
  `senderIsAdmin` (result of comparing the caller `sender` with the admin read in this call) and `share`
  (the `LpShare.shares` behind `&LpShare`); operands `shareRef`/`shareField k`/`uid`/`feedVal p ts ma`; new
  instructions `objectIdFeed`, `packFeed`, `packPriceSet`, `shareFeed`, `callObjectNew`; `eq` on two `.addr`
  yields `.bool senderIsAdmin`; `immBorrowField`/`mutBorrowField`/`readRef`/`writeRef` support `feedRef`/`shareRef`
  and feed field 3 = admin (`.addr`); `immBorrowLoc` handles a `PriceFeed` value local.
* `Spec/Small.lean` (now imports `Spec.MoveVM` only): **5 more functions refined end-to-end** (all 11 branches,
  0 warnings):
  - `lp_supply_exec` (4 instr.) and `shares_of_exec` (4 instr.).
  - `set_paused_exec` (17 instr.): `setPausedModel s paused adminOK`; wrong admin → abort 4; else writes
    `Market.paused`; `adminOK` is the abstract address-equality bit (`M.senderIsAdmin`).
  - `set_price_exec` (44 instr.): `setPriceModel` with the admin guard (abort 4) and `price > 0` (abort 3),
    writes `feed.price`/`feed.ts_ms` and returns the new `[price, now, max_age]`.
  - `new_feed_exec` (44 instr.): `newFeedModel` with `price > 0` (abort 3), `max_age > 0` (abort 9),
    `clock::timestamp_ms`, `object::new`, `tx_context::sender`, `Pack PriceFeed`, `object::id`, `Pack PriceSet`,
    `event::emit`, `transfer::share_object`; returns the shared feed as `[price, ts, max_age]`.
* `lake build` = 40 jobs, 0 warnings (rebuilt Perps 434 s and SettleClose 85 s with the extended state);
  `lake build lskTool` = 51 jobs, 0 warnings; `lake exe lskTool test` 20/20. Axioms for the five new theorems:
  `[propext, Classical.choice, Quot.sound]`.

## 0.31.0

* `Spec/Small.lean` (new, added to `defaultTargets` together with `Spec.SettleClose`): **`poke` (10 instructions) and
  16 views refined end-to-end** against `Spec.exec` — every step proved, no hypotheses:
  - `pokeProgram` / `poke_exec`: `price_checked` (abort 3 on price 0, abort 2 on stale feed), `clock::timestamp_ms`,
    `accrue` via `accrueModel`; returns the same ok state / abort as `pokeModel`.
  - market u64/u128 views: `long_size`, `short_size`, `funding_long`, `funding_short`, `last_funding_ms`
    (`marketRead_exec` generic theorem, 4 instructions each); `vault_value`, `liquidity_value`, `insurance_value`
    (`balViewProgram`, 4 instructions each).
  - feed views: `feed_price`, `feed_ts` (4 instructions each).
  - account views: `size_of`, `is_long_of`, `entry_price_of`, `collateral_of` (4 instructions each);
    `account_of` (6 instructions: ok yields `.acctVal`; missing account aborts `0x20005`);
    `has_account` (5 instructions: yields `.bool acctPresent`).
* `lakefile.toml`: `defaultTargets` now explicitly includes `Spec.SettleClose` and `Spec.Small` (a new module under
  `Spec/` was invisible to plain `lake build` before). `lake build` = 40 jobs, 0 warnings; `lake build lskTool` =
  51 jobs, 0 warnings; `lake exe lskTool test` 20/20.
* Axioms (`#print axioms`): `poke_exec`, `account_of_present`, `vault_value_exec` and the other views depend only on
  `[propext, Classical.choice, Quot.sound]`.

## 0.30.0

* `Spec/SettleClose.lean`: **`settle_close` (246 instructions) composed** — `settleCloseProgram` is the contiguous
  0–245 bytecode built from the nine proved tramos; a small-step `runN` plus `RunOutcome`/`ExecOutcome` compose the
  stage transitions (guard 0–30, calc 31–78, fee 79–99, gain 100–123, pay 124–142, join 143–155, fee_eff 156–168,
  size 169–204, finish 205–245) into `settleClose_exec`: for `a.size > 0`, `exec settleCloseProgram 246 (scEntry s a true price)`
  returns exactly `settleCloseModel s a price` — the same ok state + payout (with the `Account` zeroed:
  `settleCloseAcct`) or the same abort/overflow. `settleClose_absent` covers the missing-account abort 5.
  All 11 error branches are proved (aborts 13/8/`0x2000b`/5 and the four `arithmeticOverflow` paths: u128 fee mul,
  liquidity join, `insurance` join, `long_size`/`short_size` sub). Axioms: `[propext, Classical.choice, Quot.sound]`;
  0 warnings.
* `Spec/PerpsDefs.lean`: `settleCloseModel` (plus `settleCloseModelAfterSize`, `settleCloseModelMid`,
  `settleCloseModelAfterPay`, `settleCloseModelTail`) and `settleCloseAcct` moved here and extended with the u128
  fee-multiplication overflow check (`notl ≠ 0 ∧ div (mul notl b) notl ≠ b → arithmeticOverflow`), matching the
  `Mul` instruction at pc 88; `settleAccNow` moved here too.
* `Spec/MoveVM.lean`: `Ins.callSettleClose` now applies `settleCloseModel m.mkt m.acct price` and updates
  `mkt`/`acct` (`settleCloseAcct`) with the real `Coin<SUI>` payout; the `M.payout` abstraction field is removed.
* `Spec/Perps.lean`: `close_exec` updated — with `accrueModel s p now = .ok s'`, `close` ends with the model's
  `mkt'`, `settleCloseAcct a`, and `[.coin pay]` (or the model's error), closing the 0.28.0 limitation.

## 0.29.0

* `Spec/Perps.lean`: `settleCloseModel` / `settleCloseModelMid` defined — the pure semantics of `settle_close` as the
  nine proved tramos compute it (`size = 0` → abort 13; `owed`, `gain`, `loss`, `fee`; `vault.split(collateral)`
  aborts `0x2000b` if `collateral > vault`; `gain > 0` join into `liquidity` with abort 8 when `gain > liquidity`;
  `debit = u128(loss) + u128(owed)`, `pay = min(settle, debit)` joined into `liquidity`;
  `fee_eff = min(fee, settle)` joined into `insurance`; `size` decrement on `long_size`/`short_size`; returns the
  post state and `payout`). **Step 1 of 4 only**: the composition theorem (`settleCloseModel` ↔ `exec` of the 246
  instructions) is not proved yet, so `Ins.callSettleClose` still uses the `M.payout` abstraction.

## 0.28.0

* `Spec/Perps.lean`: `closeProgram` / `close_exec` — `close` (17 instructions): `price_checked` (via
  `Ins.callPriceChecked`, whose equivalence with `priceCheckedProgram` is `callPriceChecked_refines`), `price` into
  local 4, `accrue` at `clock::timestamp_ms` (via `Ins.callAccrue`/`accrueModel`), `tx_context::sender`
  (`FreezeRef` + `Ins.callSender`), `settle_close(&mut Market, who, price, ctx)` and `Ret`. Postcondition (fresh feed,
  `accrueModel s p now = .ok s'`): `pc = 16`, stack `[.coin pay]`, `mkt = s'`, `acct` unchanged, locals 0–4 consumed.
  Axioms: `[propext, Classical.choice, Quot.sound]`; 0 warnings.
* Machine: `Ins.callSettleClose` (pops `.ctxRef :: .u64 :: .addr :: .marketRef` and pushes `.coin m.payout`) and the
  field `M.payout : UInt64`. **Documented limitation**: the arm abstracts the callee — the effect of the 246
  instructions of `settle_close` on `mkt`/`acct` (and the real payout value) is not composed into it yet; the nine
  `settleClose*` tramos are proved individually.

## 0.27.0

* `Spec/Perps.lean`: `callPriceChecked_refines` — the machine arm `Ins.callPriceChecked` is formally equivalent to
  the 46-instruction bytecode `priceCheckedProgram`: for any `m` with `pc = 0`, stack `.clockRef :: .feedRef :: t`
  and `feed = [p, ts, ma]`, one step of the arm returns exactly the bytecode's outcome (`ok r` → yield with
  `stack := r.stack ++ t`, `pc = 1`; `err e` → the same `.err e`, covering abort 3 for `p = 0` and abort 2 for a
  stale/future timestamp). Proof by cases on `priceChecked_exec`. Axioms: `[propext, Classical.choice, Quot.sound]`;
  0 warnings. The modeling note from 0.22.0 is closed.

## 0.26.0

* `Spec/Perps.lean`: `withdrawAbort6Program` / `withdrawAbort6_exec` (98–103: the `amount > free` path drops `market`
  and `ctx` and aborts 6) and `withdrawKeptProgram` / `withdrawKept_exec` (104–134: `kept = free - amount` into
  local 10, the `size > 0` test, `notional_of(size, price) ≤ kept * max_leverage` with the `Mul` u128 overflow check,
  `Le`, `Abort 12`; exits `pc = 135` or `.moveAbort 12`). Models `withdrawKept`, `withdrawLeveraged`. Postcondition:
  `pc = 135`, empty stack, `mkt` unchanged, `locals[10]? = some (.u64 (withdrawKept free amount))`, and the
  `size = 0` / leverage-ok / leverage-bad split. Axioms: `[propext, Classical.choice, Quot.sound]`.
  **`withdraw` is now bytecode-refined in full (172/172 instructions).**
* Proof note: the `brFalse` over `decide (notional ≤ 0)` lands in the instruction index; the rewrite only goes through
  once every subterm is kept in its definitional form — `hlev : U128.mul ... = withdrawLeveraged ...` (instead of
  unfolding `withdrawLeveraged` under `decide`, which changes the `Decidable` instance) plus `hwk`, `ite_eq_left hdiv`,
  `ite_eq_right hk`, and `h0B` built at `Fin.val`/`Nat` level for the `kept = 0` branch.

## 0.25.0

* `Spec/PerpsDefs.lean` + `Spec/MoveVM.lean`: `MarketState.maxLeverage` (field 11, `Market.max_leverage`) added to the
  structure and to `MarketState.read` / `MarketState.write`, with the doc comment of `MarketState` adjusted.
* `withdraw` 98–134 is **not proved yet**. The attempted `withdrawAbort6_exec` (98–103) / `withdrawKept_exec`
  (104–134: `kept = free - amount`, `size > 0` leverage check, `Abort 12`) did not close: the `brFalse` over
  `decide (notionalResult a.size p ≤ prod)` leaves the `if` inside the instruction index `code[if P then 128 else
  129]?` that `simp only` neither `ite_eq_left/right` nor the `decide` equations rewrite. The work-in-progress patch
  (kept out of the tree so `lake build` stays at 0 errors / 0 warnings) is at
  `scratch/wip_withdraw_kept.patch`. Next approach: `split` on the `if` before unfolding the `exec`, or index the
  program with a `Nat` `let` bound by an equation.

## 0.24.0

* `Spec/Perps.lean`: `withdrawPayProgram` / `withdrawPay_exec` — `withdraw` instructions 135–171:
  `table::borrow_mut` of the caller's `Account` (local 7), `collateral := kept`, `funding_entry := long_acc/short_acc`
  by the `is_long` branch, `coin::take` from `Market.vault` into `out` (local 12), `object::id<Market>`, `who`,
  `amount`, `Pack[9](Withdrawn)` + `event::emit<Withdrawn>`, `MoveLoc 12; Ret`. Postcondition (with `amount ≤ s.vault`):
  `pc = 171`, stack `[.coin amount]`, `mkt = { s with vault := s.vault - amount }`,
  `acct = { a with collateral := kept, fundingEntry := if a.isLong then longAcc else shortAcc }`, locals 0/2/4/6/7/10/12/17
  consumed. Axioms: `[propext, Classical.choice, Quot.sound]`; 0 warnings.
* Machine: `Ins.coinTake` (`coin::take` on field 7, `decide (amt ≤ vault)` guard, subtracts from `vault` and pushes
  `.coin amt`), `Ins.packWithdrawn` (`.u64 :: .addr :: .addr` → `.event`).

## 0.23.0

* `Spec/Perps.lean`: `withdrawLedgerProgram` / `withdrawLedger_exec` — `withdraw` instructions 40–97:
  `table::borrow` + `ReadRef` of the caller's `Account` (local 15), `funding_long`/`funding_short` into locals 11/16,
  `is_long` branch picking `acc_now` (local 8), `owed = funding_owed_of(size, acc_now, funding_entry)` (local 13),
  the `owed < collateral` guard (`Abort 6` otherwise), `free = collateral - owed` (local 9) and the `amount ≤ free`
  test. Models `withdrawAccNow`, `withdrawOwed`, `withdrawFree`. Postcondition: with `withdrawOwed s a < a.collateral`,
  `mkt` and `acct` unchanged, `locals[15]? = some .acctVal`, locals 11/16 the funding accumulators,
  `locals[9]? = some (.u64 (withdrawFree s a))`, locals 8/13 consumed, and either
  `decide (amount ≤ withdrawFree s a) = true` with `pc = 104` or `= false` with `pc = 98`. Axioms:
  `[propext, Classical.choice, Quot.sound]`; `lake build` 0 warnings (replaced deprecated `if_neg`/`if_pos` by
  `ite_eq_right`/`ite_eq_left` in the `simp only` lists).

## 0.22.0

* Removed the `callAccrue`-as-identity limitation of 0.21.0: `Ins.callAccrue` now applies the real
  `accrueModel` (the function `accrue_exec` proves the 90 instructions of `accrue` compute, aborts included), so
  `withdrawGate_exec` concludes `m.mkt = s'` from `hacc : accrueModel s p now = .ok s'`. To break the import cycle,
  `MarketState`, `AccountState` (structures) and `accrueElapsed`/`accrueTotal`/`accrueDelta`/`accrueStep`/`accrueModel`
  moved from `Spec/Perps.lean` and `Spec/MoveVM.lean` into `Spec/PerpsDefs.lean` (which now imports `Kit` and opens it).
  Axioms of `withdrawGate_exec` unchanged: `[propext, Classical.choice, Quot.sound]`; `lskTool test` 20/20.
* Still a modeling note: the `callPriceChecked` arm reproduces the price/abort behaviour of `price_checked`
  (aborts 3/2, freshness `ts ≤ now`, `now - ts ≤ max_age_ms`) but the equivalence between the arm and
  `priceCheckedProgram` is not yet a proved lemma.

## 0.21.0

* `Spec/Perps.lean`: `withdrawGateProgram` / `withdrawGate_exec` — `withdraw` instructions 15–39: `price_checked`
  (local 14), `accrue` (local 0, price, clock timestamp), `tx_context::sender` (`FreezeRef` + sender → local 17),
  `table::contains` and the no-account `Abort 5` with its two drops; exit `pc = 40`. Postcondition: with a fresh feed
  (`p ≠ 0`, `ts ≤ now`, `now - ts ≤ maxAge`) and `acctPresent = true`, `pc = 40`, empty stack, `locals[14]? = some (.u64 p)`,
  `locals[17]? = some .addr`, `mkt` unchanged; `acctPresent = false` gives `.moveAbort 5`. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
* Machine: `Ins.callPriceChecked` (feed price, aborts 3/2 on zero/stale like `price_checked`), `Ins.callAccrue`
  (identity on `mkt` in this frame — limitation), `Ins.callSender` (`.ctxRef` → `.addr`), `FreezeRef` on `.ctxRef`.

## 0.20.0

* `Spec/Perps.lean`: `withdrawGuardProgram` / `withdrawGuard_exec` — `withdraw` instructions 0–14: the `amount > 0`
  guard (`Gt` on `amount` vs 0, `BrFalse 5`, `Branch 15`, `Abort 1` with the four `MoveLoc`/`Pop` drops in the abort
  path). Postcondition: `decide (0 < amount) = true` with `pc = 15`, empty stack and `mkt` unchanged, or
  `decide (0 < amount) = false` with `e = .moveAbort 1`. Axioms: `[propext, Classical.choice, Quot.sound]`.

## 0.19.1

* `bin/LskMain.lean` (`lskTool test`, now 20/20): five regression checks for the machine arms added for
  `settle_close` 205–245 — `balJoinField` returns `.u64 (v + amt)` and updates `liquidity`; `freezeRef` on a
  `.marketRef` followed by `objectIdMarket` yields `.addr`; `packClosed` builds `.event` and `emitClosed` drops it;
  `coinFromBalance` accepts `.ctxRef` above `.bal`; `tableBorrow` + `mutBorrowField`/`writeRef` on `.acctField`
  zeroes `Account.size`. (Each probe program needs a trailing `.ret`: `exec` keeps fetching past the last instruction
  otherwise.)

## 0.19.0

* `Spec/Perps.lean`: `settleCloseFinishProgram` / `settleCloseFinish_exec` — `settle_close` instructions 205–245:
  `table::borrow_mut` of the caller's `Account` (`TableBorrow` into local 7), zeroing of `size`, `entry_price`,
  `collateral` (`u64`) and `funding_entry` (`u128`), `payout = balance::value(settle)` (`ImmBorrowLoc 19`, `balValue`),
  `coin::from_balance` (`Coin<SUI>` into local 14), `object::id<Market>` (`MoveLoc 0; FreezeRef; objectIdMarket`),
  `Pack Closed` (`packClosed`: id, who, size, gain, payout) + `event::emit<Closed>`, `MoveLoc 14; Ret`.
  Postcondition: `pc = 245`, stack `[.coin settleAmt]`, `mkt` unchanged, `acct` with those four fields zeroed,
  locals 0/1/3/7/12/14/17/19 consumed. Unconditional (no branches, no hypotheses). Axioms:
  `[propext, Classical.choice, Quot.sound]`. **`settle_close` is now bytecode-refined in full (246/246).**
* Machine additions used here: `AccountState.write` + `WriteRef` on `.acctField`; `MutBorrowField` on `.acctRef`;
  `FreezeRef` on `.marketRef`/`.acctRef`; `CoinFromBalance` accepting `.ctxRef` above `.bal`; `Ins.packClosed` and
  `Operand.event` for the `Closed` event value.

## 0.18.0

* `Spec/Perps.lean`: `settleCloseStepProgram` / `settleCloseStep_exec` — `settle_close` instructions 169–204: the
  `fee_eff > 0` join `insurance.join(settle.split(fee_eff))` (`MutBorrowField 10`, `MutBorrowLoc 19`, `balSplit`,
  `balJoinField 10`, `Pop`) and the `is_long` branch subtracting the position `size` from `Market.long_size` (0) or
  `Market.short_size` (1) (`ImmBorrowLoc 18`, `ImmBorrowField 1`, `Sub`, `MutBorrowField`, `WriteRef`). Postcondition:
  `pc = 205`, empty stack, `vault`/`liquidity` unchanged, `insurance` grows by `fee_eff` only when `0 < fee_eff`,
  `locals[19]? = some (.bal (settleAmt - fee_eff))` in that case, and `longSize`/`shortSize` decremented by the size on
  the account's side. Conditional on `fee_eff ≤ settleAmt`, `¬ (insurance + fee_eff < insurance)`,
  `¬ (longSize < size)`, `¬ (shortSize < size)`. Axioms: `[propext, Classical.choice, Quot.sound]`.
* Machine: `MarketState.insurance` (field 10) added to `read`/`write`/`balOf`/`setBal`.

## 0.17.0

* `Spec/Perps.lean`: `settlePayJoinProgram` / `settlePayJoin_exec` — `settle_close` instructions 143–155: `pay` into
  local 16, the `pay > 0` test and the join `liquidity.join(settle.split(pay))` (`MutBorrowField 8`,
  `MutBorrowLoc 19`, `balSplit`, `balJoinField 8`, `Pop`); exit `pc = 156` in both the skipped and the join path.
  Postcondition: `pc = 156`, empty stack, `vault` unchanged, `decide (0 < pay) = true` with `liquidity' = liquidity +
  pay`, `locals[19]? = some (.bal (settleAmt - pay))` and `locals[16]? = some .uninit`, or `decide (0 < pay) = false`
  with the state untouched and `locals[16]? = some (.u64 pay)`. Conditional on `pay ≤ settleAmt` and
  `¬ (liquidity + pay < liquidity)`. Axioms: `[propext, Classical.choice, Quot.sound]`.
* Machine fix found with `#eval`: `balJoinField` now pushes `.u64 (v + amt)` (the framework's `balance::join` returns
  the new amount; `settle_close` 155 is a `Pop`); `joinVault_conserves` postcondition updated to
  `m.stack = [.u64 (s.vault + amt)]`.

## 0.16.0

* `Spec/Perps.lean`: `settleFeeEffProgram` / `settleFeeEff_exec` — `settle_close` instructions 156–168:
  `fee_eff = min(fee, settle.value())` into local 11 (`Gt` on `fee` vs `balance::value(settle)`, the two `StLoc 6`
  paths and `MoveLoc 6; StLoc 11`). Postcondition: `pc = 169`, empty stack, `mkt` unchanged, and the two cases keyed by
  `decide (settleAmount < fee)` — local 11 gets `settleAmount` (fee branch taken) or `fee` (local 10 consumed by
  `MoveLoc 10`). Axioms: `[propext, Classical.choice, Quot.sound]`.

## 0.15.0

* `Spec/Perps.lean`: `settlePayProgram` / `settlePay_exec` — `settle_close` instructions 124–142: `debit = loss +
  owed` in `u128` (`CastU128` twice, `Add` with `addOverflow` discharged by `addOverflow_ofU64`), the comparison
  `debit > settle.value()` (`ImmBorrowLoc 19`, `balValue`, `CastU128`, `Gt`) and `pay = min(settle.value(), debit)`
  into local 5 (`settle.value()` when `debit > value`, else `debit as u64` via `CastU64`). Postcondition: `pc = 143`,
  empty stack, `mkt` unchanged, and the two cases keyed by the `decide` of the comparison; both branches of the bytecode
  covered. Axioms: `[propext, Classical.choice, Quot.sound]`.

## 0.14.0

* `Spec/Perps.lean`: `settleGainProgram` / `settleGain_exec` — `settle_close` instructions 100–123 (the `gain > 0`
  block): `Gt` on `gain`, `balance::value(liquidity) ≥ gain` else abort 8 (`EVaultInsolvent`), then
  `settle.join(liquidity.split(gain))` (`MutBorrowLoc 19`, `MutBorrowField liquidity`, `balSplitField 8`, `balJoin`,
  `Pop`); falls to pc 124 in both the `gain = 0` skip and the join path. Postcondition: `pc = 124`, empty stack,
  either `gain = 0` with the state untouched, or `0 < gain`, `gain ≤ liquidity`,
  `liquidity' = liquidity - gain` with `liquidity'.toNat + gain.toNat = liquidity.toNat`, `vault` untouched and
  `locals[19]? = some (.bal (settleAmt + gain))`; err case: `0 < gain`, `liquidity < gain`, code 8. Dummy `ret`s at
  indices 0–99 preserve the bytecode's absolute jump targets. Axioms: `[propext, Classical.choice, Quot.sound]`.
* Machine fixes found while transcribing the block: `Ins.mutBorrowLoc` (borrow a `Balance` local → `balLocRef`);
  `balSplit` and `balJoin` take the amount on top of the stack and the reference below (`Call balance::split(&mut b,
  amt)` / `balance::join(&mut b, src)`), and `balJoin` returns the new amount (`u64`) as the framework does.

## 0.13.0

* `Spec/Perps.lean`: `settleFeeProgram` / `settleFee_exec` — `settle_close` instructions 79–99 (21 instructions):
  `notional_of(size, price)` (`Ins.callNotional`, `notionalResult` in `Spec/PerpsDefs.lean`), the fee
  `notional * open_fee_bps / 10000` in `u128` cast to `u64` (local 10), `MutBorrowField Market.vault` +
  `Account.collateral`, `balance::split` (`balSplitField 7`) into `settle` (local 19). Conditional on the two facts the
  VM can really abort on: the `u128` mul check `div (mul N bps) N = bps` and `collateral ≤ vault`; the postcondition
  gives `pc = 100`, empty stack, `locals[10]?` = fee, `locals[19]? = some (.bal collateral)`, `vault' = vault -
  collateral` and `vault'.toNat + collateral.toNat = vault.toNat`. Machine additions: `Ins.callNotional`,
  `MarketState.openFeeBps` (field 9) with `read`/`write`. File-level `set_option maxHeartbeats 4000000` (with the
  extra `step` arms the older proofs timed out at `whnf`).
* Axioms: `[propext, Classical.choice, Quot.sound]`.

## 0.12.0

* **`Balance<SUI>` / `Coin<SUI>` model with conservation** for the rest of `settle_close`: `MarketState` gains
  `vault`/`liquidity` (fields 7/8, amounts) with `balOf`/`setBal`; operands `bal amt`, `balLocRef i`, `coin amt`;
  instructions `balSplitField k` (`MutBorrowField`+`balance::split` → new `bal`, field loses `amt`, abort `0x2000b` on
  underflow), `balValueField k` (`balance::value`), `balJoinField k` (`balance::join`, `arithmeticOverflow` on wrap),
  `balValue`/`balSplit`/`balJoin` on a local balance (`ImmBorrowLoc` on a `.bal` local now yields `balLocRef i`),
  `coinFromBalance` (`bal → coin`), `objectIdMarket` (`object::id<Market>` → `addr`), `emitClosed`
  (`event::emit<Closed>` drops the event).
* `Spec/Perps.lean`: `splitVault_conserves` — `balance::split` on `Market.vault`: if `amt ≤ vault` the VM returns the
  new balance `[.bal amt]`, `vault' = vault - amt`, `liquidity` untouched, and `vault'.toNat + amt.toNat = vault.toNat`
  (conservation); otherwise `.err (.moveAbort 0x2000b)`. `joinVault_conserves` — with `¬ (vault + amt < vault)` the
  join returns `[]` with `vault' = vault + amt` and `liquidity` untouched. Axioms: `[propext, Classical.choice,
  Quot.sound]`.

## 0.11.0

* `Spec/Perps.lean`: `settleCalcProgram` / `settleCalc_exec` — `settle_close` instructions 31–78 (48 instructions):
  `acc_now` (the `is_long` branch over `Market.funding_long`/`funding_short` via `ImmBorrowLoc 18` +
  `Account.is_long`), `owed = funding_owed_of(size, acc_now, funding_entry)` (`callFundingOwed`),
  `gain = pnl_of(size, entry_price, price, is_long)` and `loss = pnl_of(size, price, entry_price, is_long)` (the two
  `callPnl`), read through `ImmBorrowLoc`/`Account` fields. Entry `pc = 31`, exit `pc = 79` (a `ret` sentinel in the
  program, fuel 60 since the two `is_long` paths differ in length: 44 vs 43 steps). The theorem states `pc = 79`,
  empty stack and the three results in locals 15 (`owed`), 12 (`gain`), 13 (`loss`); local 8 (`acc_now`) is consumed
  by `MoveLoc 8` at instruction 49 and is therefore `uninit` (asserting it was the one remaining error).
  Axioms: `[propext, Classical.choice, Quot.sound]`.

## 0.10.1

* Machine prep for the rest of `settle_close`: `Ins.callFundingOwed` models `Call funding_owed_of(u64, u128, u128)`
  (pops `size`, `acc_now`, `funding_entry`, pushes `fundingOwedResult`); `fundingOwedCore`/`fundingOwedResult` moved
  to `Spec/PerfsDefs` (file `Spec/PerpsDefs.lean`) so the machine can use them.
* Not proved yet: instructions 31–78 of `settle_close` (`acc_now`/`owed`/`gain`/`loss`, 48 instructions). Two
  traps hit while trying: (1) the `is_long` branches have different lengths (44 vs 43 steps), so a fixed fuel count
  runs one of them off the end of the program (`exec 0` is `.err (.moveAbort 0xf0001)`); end the program with a `.ret`
  sentinel and give fuel above the longest path; (2) `cases ha : a.isLong` substitutes only the syntactic projection
  in the goal — the `a.isLong` hidden inside `AccountState.read` after unfolding needs `ha` in the `simp` list.

## 0.10.0

* **Layer 2/4 toward `settle_close`**: machine gains `AccountState` (size, isLong, entryPrice, fundingEntry,
  collateral), operands `addr`/`ctxRef`/`acctRef`/`acctVal`/`acctField k`, state `acctPresent : Bool` and
  `acct : AccountState`, `accountField`-style `readRef`, instructions `tableContains` (`table::contains` on
  `marketField 6`, the `accounts` table) and `tableBorrow` (`table::borrow` → `.acctRef`), and `immBorrowLoc i`
  (borrow a local holding an `Account` value).
* `Spec/Perps.lean`: `settleGuardProgram` / `settleGuard_exec` — the first 31 instructions (0–30) of
  `perps::market::settle_close`: `accounts.contains(who)` else abort 5 (`ENoAccount`), `table::borrow` + `ReadRef`
  into local 18, `ImmBorrowLoc` + `Account.size` `ReadRef`, `size > 0` else abort 13 (`ENoPosition`), and `Branch 31`
  (sentinel `ret`). The theorem gives both abort codes with their exact preconditions and, when both guards pass,
  `pc = 31`, empty stack and the state unchanged (the account was only read).
* All `simp only` in `Spec/Perps.lean` now use `simp (config := { maxSteps := 4000000 }) only [...]`: with the
  extra `step` arms the old proofs overflowed simp's default step budget.

## 0.9.0

* **Layer 2 (cont.) — the `Market` reference**: `Spec/MoveVM` gains `MarketState` (the `Market` fields `accrue` touches:
  `longSize`, `shortSize`, `fundingBps`, `lastFundingMs` (`u64`), `fundingLong`, `fundingShort` (`u128`), indexed 0–5),
  operands `marketRef` / `marketField k`, state field `mkt : MarketState := {}`, `MarketState.read` / `.write` for
  `readRef` / `writeRef` through a `Market` field reference (`immBorrowField` and `mutBorrowField` on `marketRef`),
  and the two framework/local calls of the module as instructions: `callFundingRate` (`Call funding_rate_bps`,
  `fundingRateResult`) and `callFundingDelta` (`Call funding_delta`, `fundingDeltaResult`).
* `Spec/PerpsDefs.lean`: `fundingRateTotal/Skew/Ratio/Result` and `fundingDeltaResult` moved there (the machine needs
  them for the call arms).
* `Spec/Perps.lean`: `accrueProgram` / `accrue_exec` — the 90 instructions of `perps::market::accrue` for every
  `MarketState`, `price` and `now`: the `elapsed` branch with `u64` `Gt`/`Sub`, the `u128` total and its `Gt`, the two
  calls (`funding_rate_bps`, `funding_delta`), the crowded-side `u64` skew tests, the `u128` `Add` of `funding_long`
  or `funding_short` (overflowing abort = `arithmeticOverflow`), and `last_funding_ms := now` through
  `MutBorrowField` + `WriteRef`. `accrueModel`/`accrueStep` are the model. Axioms: `[propext, Classical.choice,
  Quot.sound]`. Note the simp config: `simp (config := { maxSteps := 4000000 }) only [...]` for programs this long
  (there is no global `maxSteps` option), and `MarketState.read`/`.write` must be in the simp list so `s.read k`
  reduces.

## 0.8.0

* **Layer 2** (references, `FreezeRef`, the clock): `Spec/MoveVM` gains the operands `feedRef`, `feedField k`,
  `clockRef`; the state gains `feed : List UInt64` and `now : UInt64` (both with defaults, so existing initial states
  are unaffected); `immBorrowField` on `feedRef` yields `feedField k` (read-only, `mutBorrowField` stays `obj`-only),
  `readRef` reads `feed[k]`, `freezeRef` is the identity on references (`&mut T` → `&T`), and `callTsMs` models
  `Call clock::timestamp_ms(&Clock)` (pops the clock reference, pushes `m.now`).
* `Spec/Perps.lean`: `priceCheckedProgram` / `priceChecked_exec` — the 46 instructions of
  `perps::market::price_checked(feed, clock)`: `ImmBorrowField`+`ReadRef` on `PriceFeed` (`price`=0, `ts_ms`=1,
  `max_age_ms`=2, per the field-ordinal rule), `Call clock::timestamp_ms`, `Gt`/`Ge`/`Sub`/`Le`, the `BrFalse`/`Branch`
  skeleton, and aborts 3 (`EBadPrice`) and 2 (`EStalePrice`). The theorem states both directions: if the VM returns,
  the price is positive and fresh (`priceCheckedOK`); if it aborts, code 3 with `price = 0` or code 2 with a future
  or stale timestamp. Axioms: `[propext, Classical.choice, Quot.sound]`.

## 0.7.0

* `Spec/PerpsDefs.lean`: `pnlCore`/`pnlResult` moved here so the machine can model `Call pnl_of`.
* `Spec/MoveVM`: `Ins.callPnl` — `Call pnl_of(size, entry_price, price, is_long)`: pops the four arguments and
  pushes `pnlResult` (the function `pnl_exec` proved the callee returns).
* `Spec/U128.lean`: `subOverflow` / `subOverflow_eq_false_of_not_le`; the `u128` `Sub` arm of `Spec.exec` tests it.
* `Spec/Perps.lean`: `equityProgram` / `equity_exec` — the 38 instructions of `perps::market::equity_of` for every
  `(collateral, size, entry_price, is_long, price, funding_owed)`: two `callPnl` (`gain`, `loss`), the `u128` sums
  `gross`/`debit`, the `Le` branch and `Sub`/`CastU64`; `equityModel` is `collateral + gain - loss - funding` floored
  at 0. Axioms: `[propext, Classical.choice, Quot.sound]`. Layer 1 (the six pure functions of the module) is complete.

## 0.6.0

* `Spec/U128.lean`: `addOverflow` (the `u128` `Add` overflow test as a Bool), `addOverflow_ofU64` (two `u64`s added
  in `u128` never overflow) and `div_mul_ofU64_of_ne` (`(ofU64 a * ofU64 b).div (ofU64 a) = ofU64 b` for `a ≠ 0`).
* `Spec/MoveVM`: the `u128` `Add` arm of `Spec.exec` tests `U128.addOverflow`.
* `Spec/Perps.lean`: `fundingRateProgram` / `fundingRate_exec` — the 39 instructions of
  `perps::market::funding_rate_bps` for every `(long_size, short_size, funding_bps)`, unconditional: `total = 0` → 0,
  `short < long` → `long - short`, else `short - long`, and `funding_bps * skew / total` in `u128` (no overflow, by
  `addOverflow_ofU64` and `div_mul_ofU64_of_ne` instead of hypotheses).

## 0.5.0

* `Spec/Perps.lean`: `pnlProgram` / `pnl_exec` — the 44 instructions of `perps::market::pnl_of` for every
  `(size, entry, mark, is_long)`: the `is_long` branch selecting `hi`/`lo`, the `le`/`eq` booleans, the `u64` `sub`
  and the `u128` product/division, with `pnlCore`/`pnlResult` as the result function. The model uses `match is_long`
  (an `if` on a `Bool` does not reduce after `cases`), and each branch passes `eq_true`/`eq_false` plus the
  `decide`/`==` facts to `simp only`; `set_option maxHeartbeats 4000000 in` for the 44-step run.


## 0.4.0

* `Spec/MoveVM`: `le`, `gt`, `ge` (u64 and u128), `sub`/`eq` on u128, `callFn`/`callFnN` (entry states of free
  functions); `lakefile.toml`: `defaultTargets = ["Kit", "Spec", "Spec.Perps"]` so `lake build` compiles the perps layer.
* `Spec/Perps.lean`: `fundingOwedProgram` / `fundingOwed_exec` — the 40 instructions of
  `perps::market::funding_owed_of` for every `size acc entry` (branches `acc <= entry`, `size == 0`, the u128
  product/division and the clamp to `MAX_U64`; the `u128` multiplication overflow is the one hypothesis).


## 0.3.0

* `Spec/U128.lean`: a 128-bit unsigned (`Fin (2^128)`) because Lean core has no `UInt128`: `ofNat`/`ofU64` (mod
  2^128), `mul`, `div`, `toNat` lemmas and `ofU64_eq_zero_iff`; division never wraps (`div_val_eq`).
* `Spec/MoveVM`: `Spec.Ins` gains `ldConst128`, `castU128`, `castU64`, `div`; `Operand.u128`; `callArgs` for free
  functions of `u64` arguments. `Spec/Perps.lean`: the bytecode of `perps::market::notional_of` (8 instructions) and
  `perps::market::funding_delta` (13) — `notionalProgram`/`fundingDeltaProgram` with `notional_exec`,
  `fundingDelta_exec` (every argument; the `u128` multiplication overflow is the only abort, with the hypotheses
  pinned to the VM's own `mul`/`div` overflow check) and `notional_val_eq` (the result as a `Nat` is
  `size * price / 1000000`).


## 0.2.0

* `Spec.exec`: `sub`, `mul`, `lt`, `eq`, `not`, `ldTrue`, `ldFalse`, `brTrue`, `brFalse`, `branch`, `abort` (absolute
  branch targets as in the bytecode) and a `bool` operand; `subProgram`/`sub_exec` (u64 subtraction with the
  underflow abort) and `guardProgram`/`guard_exec` (`assert!`: `lt` + `brFalse` past an `abort 9`).
* `Spec/Decode`: the new opcodes, `abort` constant decoding (ULEB128), `checkSub`, `checkCounter` (checks `add` and,
  when the module has it, `sub`).
* `lskTool verdict <add|sub> <init> <amt>`: the model's verdict for a counter at `<init>`, used by `lsk devnet`.
* `lsk devnet`: publishes the project on devnet (`sui client test-publish`), creates the shared `Counter`, does a
  real `add(7)` and compares the model's verdict with `sui client ptb --dry-run` on `add(7)` and `add(2^64-1)`
  (success and arithmetic-abort); reuses `LSK_PKG`/`LSK_CTR` when set.
* Template `counter.move`: `sub`; template `Program.lean`: `sub_ok`; `lskTool test`: 15 checks.


## 0.1.0

* `Kit/`: PTB model (`Obj`, `PTBM`, `PTBM.run`, `Err`), checks, overflow-checked arithmetic, `SplitCoins`/`MergeCoins`/
  `TransferObjects` with exact effects and supply conservation, `MoveCall` on a struct of `u64` fields, JSON and
  `sui client ptb` export. No `sorry`.
* `Spec/`: `Ins` and `exec` for the bytecode subset; `ModuleSpec`, `RefinesModule`; proofs for `counter::add`
  (`add_exec`, `moveCallFieldAdd_cons`, `add_refines_iff`, `add_refines`); `resolveProgram`/`checkAdd` on a compiled
  `.mv` through leansui's decoder; the `refine_auto` tactic.
* `bin/lsk`, `bin/LskMain.lean`: `new`, `build`, `test`, `prove`, `deploy`, `verify`.
* `templates/program` (counter) and `templates/cpi` (coin payment with supply conservation).
* `docs/kit.md`: the chain of the proof, what is not proved, differences with the Solana kit.
