# lean-sui-kit

Build a Sui Move package and prove, in Lean 4, what a programmable transaction block does with it.

    bin/lsk new hello
    cd hello
    bin/lsk build     # lake build; sui move build; the .mv is checked to be the literal the proof is about
    bin/lsk test      # the model on concrete blocks; sui move test if the package has tests
    bin/lsk prove     # #print axioms: only propext, Classical.choice, Quot.sound
    bin/lsk devnet    # publish on devnet and compare the model's verdict with `sui client ptb --dry-run`

`lsk new hello --cpi` gives the coin-payment template instead of the counter.

What is proved, what the compiler check closes and what is assumed: [`docs/kit.md`](docs/kit.md).

## License

MIT (see `LICENSE`).

Requirements: Lean 4.36.0 (`lean-toolchain`), the Sui CLI (`sui move build`, 1.86.1 was used), a C compiler for Lean's
runtime. The dependency `lean-sui-client` (leansui) is pinned by commit in `lakefile.toml`; the first `lsk build` in a
new project fetches it and builds it.
