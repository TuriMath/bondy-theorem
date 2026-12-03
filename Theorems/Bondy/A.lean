import Mathlib

/-!
# Bondy's theorem: statement A (Noether, Formalizer A)

Source (Wikipedia, "Bondy's theorem"; J. A. Bondy, "Induced subsets", JCTB 12 (1972)):
> Let X be a set with n elements and let A₁, A₂, ..., Aₙ be distinct subsets of X. Then there
> exists a subset S of X with n − 1 elements such that the sets Aᵢ ∩ S are all distinct.
-/

namespace TuriMath.Bondy.A

/-- **Bondy's theorem.** Mapping from the source quote to the Lean:

* "Let X be a set" — `X : Finset α` for an arbitrary type `α : Type` with decidable equality
  (needed for `∩`; any finite set is in bijection with a `Finset` of some `Type`).
* "with n elements" — `n : ℕ` with `X.card = n`.
* "A₁, A₂, ..., Aₙ" — a family `A : Fin n → Finset α` (indices `0, …, n-1` stand for `1, …, n`).
* "subsets of X" — `∀ i, A i ⊆ X`.
* "distinct" — pairwise distinct, i.e. `Function.Injective A`.
* "there exists a subset S of X" — `∃ S, S ⊆ X ∧ …`.
* "with n − 1 elements" — `S.card = n - 1`.
* "the sets Aᵢ ∩ S are all distinct" — `Function.Injective (fun i => A i ∩ S)`.

Choice on `n = 0`: the source tacitly has `n ≥ 1` ("n − 1 elements"). No hypothesis `0 < n` is
added: with `n = 0` there are no sets `Aᵢ`, and `S = ∅` with `S.card = 0 = 0 - 1` (truncated
subtraction) satisfies the conclusion, so the case is harmless and the statement for `n ≥ 1` is
exactly the source's. -/
def Statement : Prop :=
  ∀ (α : Type) [DecidableEq α] (n : ℕ) (X : Finset α), X.card = n →
    ∀ A : Fin n → Finset α, (∀ i, A i ⊆ X) → Function.Injective A →
      ∃ S : Finset α, S ⊆ X ∧ S.card = n - 1 ∧ Function.Injective (fun i => A i ∩ S)

/-! ## Sanity section: the hypotheses can all hold at once, and the conclusion is not vacuous. -/

/-- All hypotheses hold together with `n = 2`: `X = {0, 1}`, `A 0 = ∅`, `A 1 = {0}`. -/
example : ∃ (X : Finset ℕ) (A : Fin 2 → Finset ℕ),
    X.card = 2 ∧ (∀ i, A i ⊆ X) ∧ Function.Injective A := by
  refine ⟨{0, 1}, ![∅, {0}], by decide, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all

/-- The `n = 1` case from the issue: `X = {x}`, `A 0 = {x}`, and `S = ∅` works. -/
example : ∃ S : Finset ℕ, S ⊆ {7} ∧ S.card = 1 - 1 ∧
    Function.Injective (fun i : Fin 1 => (![{7}] : Fin 1 → Finset ℕ) i ∩ S) :=
  ⟨∅, by simp, by simp, fun i j _ => Subsingleton.elim i j⟩

/-- The conclusion has content: for `X = {0, 1}`, `A = ![∅, {0}]`, deleting `0` fails
(`S = {1}` makes both traces empty), so the choice of `S` matters. -/
example : ¬ Function.Injective
    (fun i : Fin 2 => (![∅, {0}] : Fin 2 → Finset ℕ) i ∩ {1}) := by
  intro h
  have := h (a₁ := 0) (a₂ := 1) (by decide)
  exact absurd this (by decide)

end TuriMath.Bondy.A
