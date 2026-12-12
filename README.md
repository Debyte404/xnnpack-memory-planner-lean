# Lean model: XNNPACK memory planner interval index

Companion proofs for the XNNPACK memory planner change that indexes overlapping workspace
lifetimes with an augmented treap. Toolchain: Lean 4.37.0-rc2, Mathlib v4.37.0-rc2.

## Theorems

| Theorem | Statement |
|---|---|
| `queryList_cons` | Cons equation for the abstract query |
| `mem_queryList_iff` | The query returns exactly the values whose lifetimes overlap the query |
| `query_result_overlaps` | Every returned value overlaps the query |
| `nonoverlap_not_in_query` | A non-overlapping value is never returned |
| `placed_blocks_disjoint` | Placed values with overlapping lifetimes own disjoint memory blocks |
| `reuse_offset_eq` | In-place reuse preserves the offset |

All six are `sorry`-free. `#print axioms` reports no axioms for `queryList_cons`,
`placed_blocks_disjoint`, and `reuse_offset_eq`, and only `[propext]` for the other three.

## Scope

This is an exact `Nat` model of the query semantics and allocator invariants. It does not model
the treap implementation (BST order, priorities/balance, `max_last` pruning), IEEE arithmetic, or
the C code. Those parts are covered by the randomized brute-force oracle in XNNPACK's
`test/subgraph/memory-planner.cc`.

## Build

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```
