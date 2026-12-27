/// A shared counter, proven: `Program.lean` proves `add` against the bytecode this file compiles to; `sub` is
/// decoded to `Spec.subProgram` by `lsk test` and its machine semantics (`Spec.sub_exec`) is proved.
module hello::counter;

public struct Counter has key, store {
    id: UID,
    value: u64,
}

public fun create(ctx: &mut TxContext) {
    transfer::share_object(Counter { id: object::new(ctx), value: 0 });
}

public fun add(counter: &mut Counter, amt: u64) {
    counter.value = counter.value + amt;
}

public fun sub(counter: &mut Counter, amt: u64) {
    counter.value = counter.value - amt;
}
