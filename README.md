# Bondy's theorem

Let `X` be a finite set with `n` elements and `A_1, …, A_n` distinct subsets of `X`. Then there is a subset `S ⊆ X` with `n − 1` elements such that the sets `A_i ∩ S` are all distinct. In Lean the statement is for all `n`, with truncated subtraction; for `n = 0` it is trivially true, and for `n ≥ 1` it is exactly the source.

**Source:** Wikipedia, "Bondy's theorem"; J. A. Bondy, "Induced subsets", *J. Combin. Theory Ser. B* 12 (1972), 201–202.
**Status:** verified, Tier 3.

## What is checked

`Theorems/Bondy/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

A linear-algebra argument over `ℚ`, not Bondy's graph argument. Represent each `A_i` by its indicator vector `v_i` in `ℚ^X`. Suppose no element of `X` can be deleted, so for every `x` two of the sets are distinct only at `x`. Then every standard basis vector `e_x` lies in the span of the differences `v_i − v_{i_0}`, which has dimension at most `n − 1`. But the `e_x` span `ℚ^X`, of dimension `n`, a contradiction. Hence some element can be deleted, giving `S = X \ {x}`.

Main Mathlib lemmas: `finrank_span_finset_le_card`, `pi_eq_sum_univ`, `finrank_top`, `Module.finrank_fintype_fun_eq_card`, `Finset.card_image_le`, `Finset.card_erase_of_mem`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
