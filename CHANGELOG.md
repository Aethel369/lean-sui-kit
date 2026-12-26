# Changelog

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
