# lean-sui-kit

A Sui Move package with a Lean 4 wrapper and a machine-checked proof about a block that calls it. The layout follows
the Solana kit: `bin/lsk`, `Kit/`, `Spec/`, `templates/`.

```
lsk new <name> [--cpi]   a new project (program: the counter; --cpi: the coin payment)
lsk build                lake build; `sui move build`; check the compiled module is the program the proof is about
lsk test                 build, then the model's own checks and `sui move test` if the package has tests
lsk prove                `#print axioms` for every theorem in Proof/Axioms.lean; refuses anything but the three
lsk deploy               print the `sui client publish` commands
lsk verify               print the leansui `verify-object` command
```

## What is here

| File | Contents |
|---|---|
| `Kit/Step.lean` | The PTB model: objects (`Obj`: id, version, digest, owner, mutability, contents), the `PTBM` monad, a block that ends with nothing in flight (`PTBM.run`), `Err`. |
| `Kit/Checks.lean` | `requireObjectVersion`, `requireMutable`, `requireOwner`, `requireReceiving` and what a success means. |
| `Kit/Math.lean` | `checkedAdd64`, `checkedSub64`, `checkedMul64`, `mulDiv64`; each `_eq` is the whole behaviour. |
| `Kit/Coins.lean` | `splitCoin`, `mergeCoins`, `transferObject`; exact effects and `supply ty s' = supply ty s` for each. |
| `Kit/Call.lean` | `moveCallFieldAdd`: a `MoveCall` of one object `&mut T` and one `u64` on a struct of `u64` fields. |
| `Kit/Export.lean` | `cmdsJson`, `ptbScript`: the block's commands as JSON and as `sui client ptb` arguments. |
| `Spec/U128.lean` | the 128-bit unsigned the VM uses (`Fin (2^128)`): `ofNat`, `ofU64`, `mul`, `div`, `toNat` lemmas. |
| `Spec/Perps.lean` | bytecode-level refinement, layer 1: `notionalProgram`/`notional_exec`, `fundingDeltaProgram`/`fundingDelta_exec`, `notional_val_eq`. |
| `Spec/MoveVM.lean` | `Ins` (the bytecode subset: `ldConst128`, `castU128`, `castU64`, `div`, locals, borrows, `add`/`sub`/`mul`, `lt`/`eq`/`not`, `ldU64`/`ldTrue`/`ldFalse`, `brTrue`/`brFalse`/`branch` with absolute targets, `abort`, `pop`, `ret`), `exec` (its machine, exact per instruction), `ModuleSpec`, `RefinesModule`; `addProgram`/`add_exec`, `subProgram`/`sub_exec`, `guardProgram`/`guard_exec`, `add_refines`. |
| `Spec/Decode.lean` | `resolveProgram`: a compiled `.mv` read with leansui's own decoder (`Move.Format.deserialize`) as `Spec.Ins`, with field handles resolved to `u64`-field indices. `checkAdd`. |
| `Spec/Auto.lean` | `refine_auto`: applies a refinement theorem of `Spec` or a `Kit` step theorem. |
| `bin/lsk`, `bin/LskMain.lean` | The CLI and the Lean side of it (`lskTool`). |
| `templates/program`, `templates/cpi` | The two project templates. |

## The chain of the proof for `counter::add`

1. **Model** (`Kit`). `splitCoin`, `mergeCoins`, `transferObject`, the checks and the arithmetic have their exact
   effect proved as theorems: e.g. `splitCoin_ok` gives the whole before/after state from a successful call, and
   `supply t s' = supply t s` for every coin type. Nothing in `Kit/` is assumed.
2. **Machine** (`Spec.exec`). The instructions the compiler emits for a one-field `add`
   (`copyLoc`, `immBorrowField`, `readRef`, `moveLoc`, `add`, `mutBorrowField`, `writeRef`, `ret`) each have their
   Move semantics: `u64` addition aborts on overflow; `readRef`/`writeRef` go through the reference the borrow
   instruction produced; `ret` returns. `add_exec` is proved for every field value and every argument (no fuel
   bound is ever the stop reason: 9 steps).
3. **Refinement** (`Spec.add_refines`). `RefinesModule prog fuel field spec` says: on a well-formed block, for every
   object of the spec's type the block may mutate and every state meeting `pre`, *the bytecode returns normally
   exactly when the block's `MoveCall` succeeds*, and then `post` holds. For `counter::add` the `iff` is proved in
   both directions, including the overflow case (the bytecode aborts with `ARITHMETIC_ERROR` iff the block fails
   with `arithmeticOverflow`).
4. **Bytecode = literal** (`lsk test`). `Spec.addProgram` is a literal; the theorem is about that literal. `lsk
   test` runs `Spec.checkAdd` on the module the Sui compiler just built: leansui's decoder reads it, the field
   handle of `Counter.value` is resolved to a `u64` field index, and the instruction list is compared to
   `Spec.addProgram`. If the compiler ever emitted something else, `lsk test` fails.
5. **Axioms** (`lsk prove`). `Program.add_refines` and `Program.add_ok` depend on `[propext, Classical.choice,
   Quot.sound]` and nothing else (real output below).

## What is *not* proved, and what stands in for it

- **The leansui runtime.** `RefinesModule` is about `Spec.exec`, a machine written here with the semantics of each
  instruction, not about `Move.Vm.Session.run`. leansui's own `Proofs.Move.VmSemantics` proves properties of
  `Session.run` only for concrete states, and a symbolic simulation of that function (its main loop inlines the gas
  meter and every opcode in one body) is not what this kit does. What links the two is `lsk test`: the bytecode
  compared is the bytecode the Sui compiler produced.
- **Gas.** Not modelled as a value; a block's success says nothing about its cost. `ModuleSpec.pre` is where a
  budget hypothesis would go.
- **Versions and digests after the block.** `Obj.version` is what a block declares of an input; a block's outputs
  get their new version and digest from the network when it commits, so the `Obj` of an output keeps the input's
  version.
- **The `UID`.** `Spec` carries the `u64` fields of a struct; `id : UID` is not one of them and is not modelled.
  The field index a borrowed field resolves to is the count of `u64` fields before it.
- **New functions.** `Spec.addProgram` and `Kit.moveCallFieldAdd` are the one workload proved end to end. Another
  function needs its own instruction list, its own step proofs (or a proof that its `Spec.Ins` list is the compiled
  one: `Spec.resolveProgram` decodes it) and its own refinement theorem. `refine_auto` closes a goal from a theorem
  that already exists; it does not invent one.
- **The templates' own `lsk test`.** It checks the model on concrete blocks and checks `counter.mv`; the differential
  tests against `Session.run` are not written (the obstacles are given above).

## Comparison with the Solana kit (`lean-solana-kit`)

| | Solana kit | This kit |
|---|---|---|
| State unit | `AccountView` (raw bytes, offsets) | `Obj`: id, version, digest, owner, mutability, typed `Data` (`Coin`, `struct`) |
| Execution unit | sBPF instruction | PTB command (`MoveCall`, `SplitCoins`, `MergeCoins`, `TransferObjects`) |
| Test runtime | LiteSVM (Rust) | `Spec.exec` (Lean) + the Sui compiler (`sui move build --path Move`) |
| Refinement | `Refines Built.prog Program.entrypoint` over sBPF | `RefinesModule bytecode fuel field spec` over `Spec.Ins` |
| Gas | Excluded | Excluded from the model; a `pre` hypothesis where needed |
| Shared objects | n/a | `owner = .shared v`, `mutable` flag; the version in `Obj` is what the block declares |
| Cross-program call | `sol_invoke_signed_c` with `CpiSeesContents` | `MoveCall` with the callee's `RefinesModule` as the composition hypothesis |
| Bytecode check | built instruction array | `Spec.checkAdd` with leansui's decoder (`lsk test`) |

## Differences from the sketch this was built from

- leansui (`tidedata/leansui`, MIT, package name `lean-sui-client`) has no `PTBM`, `PTBState`, `ObjectRef`,
  `MoveVM.execute` or `RefinesModule`. Those types live in this kit (`Kit/`, `Spec/`); leansui is used for its
  decoder and as the pinned Lean 4.36 dependency, at commit `347ca936f21737be7fd8d9d8d8c0dfdcfdd8ae38`.
- `Kit/Math.lean` of the sketch left `checkedAdd64_eq` as `sorry`; here it is proved, as are `checkedSub64_eq` and
  `checkedMul64_eq`.
- The sketch's `splitCoin_balance_conserved` asked that the new coins sum to the coin's balance without requiring
  the amounts to add up to it, and its `transfer_ok` asked that every other balance stay put (the source coin
  loses `amt`). The statements here are `splitCoin_balance_conserved` (with `hsum : sumAmounts amounts = b.toNat`)
  and `transferObject_ok` (the object moves, the source is gone).
- `counterSpec` in the sketch used `amt` without binding it, and `refine_auto`'s `first | apply ...` cannot close
  a goal whose conclusion does not unify with the theorems' conclusions. `refine_auto` here is a small elaborator
  that tries `Spec`'s refinement theorems and `Kit`'s step theorems in turn.
- `sui move build --skip-fetch-latest-git-deps` does not exist in sui 1.86.1; `lsk` runs `sui move build --path
  Move` with `SUI_CONFIG_DIR` pointing at a key-less config, so a build never creates a wallet.
- `struct Counter` needs `public struct Counter` from edition 2024 on.
- `lsk` uses a `path` dependency on the kit (no GitHub repository is needed to `lsk new` a project).

## Devnet

`lsk devnet` (documented in `DEVNET.md` of `lean-sui-proofs` / `-amm` / `-launch` for what devnet in sui 1.86 needs):
it publishes the template project with `sui client test-publish --build-env testnet Move`, creates the shared
`Counter`, does a real `add(7)`, and compares `lskTool verdict` (the model's `Spec.exec` verdict for the counter's
value before the call) with `sui client ptb --dry-run` for `add(7)` (success) and `add(2^64-1)` on 7 (arithmetic
abort). Requires `SUI_CONFIG_DIR` pointing at a funded devnet wallet (`~/.sui-devnet`) with `devnet` active; set
`LSK_PKG`/`LSK_CTR` to skip the publish. What it compares is success/abort, not gas or the error code.

## Reproduce

```
bin/lsk new hello && cd hello && lsk build && lsk test && lsk prove
SUI_CONFIG_DIR=~/.sui-devnet lsk devnet
```
