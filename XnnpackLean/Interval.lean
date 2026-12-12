import Mathlib

/-!
# Interval query and allocator invariants

Model of the memory planner's interval index:

* `Overlaps` is the inclusive lifetime-overlap predicate used by the planner.
* `queryList` is the abstract query; `mem_queryList_iff` proves it returns
  exactly the values whose lifetimes overlap the query.
* `PlacedInvariant` is the allocator invariant: blocks whose lifetimes overlap
  never overlap in memory; `placed_blocks_disjoint` exposes it.
* `reuse_offset_eq` is the in-place reuse rule.

Scope: exact integer model. It does not model the treap implementation (BST
order, priority balance, max-last pruning), IEEE arithmetic, or the C code.
The treap's behavior is covered by the randomized brute-force test.
-/

namespace XnnpackInterval

structure Interval where
  first : Nat
  last : Nat
deriving DecidableEq, Repr

/-- Inclusive lifetime overlap. -/
abbrev Overlaps (a b : Interval) : Prop :=
  a.first ≤ b.last ∧ b.first ≤ a.last

/-- Abstract query: the expected interval set. -/
def queryList : List Interval → Interval → List Interval
  | [], _ => []
  | i :: rest, q =>
      if Overlaps i q then i :: queryList rest q else queryList rest q

theorem queryList_cons (h t q) :
    queryList (h :: t) q =
      if Overlaps h q then h :: queryList t q else queryList t q := rfl

theorem mem_queryList_iff (s : List Interval) (q i : Interval) :
    i ∈ queryList s q ↔ i ∈ s ∧ Overlaps i q := by
  induction s with
  | nil => simp [queryList]
  | cons h t ih =>
      rw [queryList_cons]
      by_cases hov : Overlaps h q
      · rw [if_pos hov]
        simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨hi, ho⟩)
          · exact ⟨Or.inl rfl, hov⟩
          · exact ⟨Or.inr hi, ho⟩
        · rintro ⟨rfl | hi, ho⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hi, ho⟩
      · rw [if_neg hov]
        simp only [List.mem_cons, ih]
        constructor
        · rintro ⟨hi, ho⟩
          exact ⟨Or.inr hi, ho⟩
        · rintro ⟨rfl | hi, ho⟩
          · exact absurd ho hov
          · exact ⟨hi, ho⟩

theorem query_result_overlaps {s : List Interval} {q i : Interval}
    (h : i ∈ queryList s q) : Overlaps i q :=
  ((mem_queryList_iff s q i).1 h).2

theorem nonoverlap_not_in_query {s : List Interval} {q i : Interval}
    (hi : i ∈ s) (h : ¬ Overlaps i q) : i ∉ queryList s q := by
  intro hmem
  exact h (((mem_queryList_iff s q i).1 hmem).2)

/-- A memory block `[offset, offset + size)`. -/
structure Block where
  offset : Nat
  size : Nat

def BlockDisjoint (a b : Block) : Prop :=
  a.offset + a.size ≤ b.offset ∨ b.offset + b.size ≤ a.offset

structure Placed where
  lifetime : Interval
  block : Block

/-- Every two placed values with overlapping lifetimes own disjoint blocks. -/
def PlacedInvariant (s : List Placed) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Overlaps a.lifetime b.lifetime →
    BlockDisjoint a.block b.block

theorem placed_blocks_disjoint {s : List Placed} (h : PlacedInvariant s)
    {a b : Placed} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b)
    (hov : Overlaps a.lifetime b.lifetime) :
    BlockDisjoint a.block b.block :=
  h a ha b hb hne hov

/-- Reuse is definitionally the same offset. -/
structure Reuse where
  original : Placed
  reused : Placed

def ReuseOffset (r : Reuse) : Prop :=
  r.reused.block.offset = r.original.block.offset

theorem reuse_offset_eq (r : Reuse) (h : ReuseOffset r) :
    r.reused.block.offset = r.original.block.offset := h

end XnnpackInterval
