import Mathlib

/-!
# Bondy's theorem — statement B (Formalizer B, Gauss)

Source (Wikipedia, "Bondy's theorem"; J. A. Bondy, "Induced subsets", JCTB 12 (1972)):
> Let *X* be a set with *n* elements and let *A*₁, *A*₂, ..., *Aₙ* be distinct subsets of *X*.
> Then there exists a subset *S* of *X* with *n* − 1 elements such that the sets *Aᵢ* ∩ *S*
> are all distinct.

Mapping, one line per part of the quote:
* "Let *X* be a set"                      ↦ `X : Finset α` over an arbitrary type `α` with decidable `=`.
* "with *n* elements"                     ↦ `X.card = n`, with `1 ≤ n` (for `n = 0`, "*n* − 1 elements" is meaningless).
* "*A*₁, …, *Aₙ*"                         ↦ `A : Fin n → Finset α` (index `i : Fin n` stands for `Aᵢ₊₁`).
* "subsets of *X*"                        ↦ `∀ i, A i ⊆ X`.
* "distinct"                              ↦ `∀ i j, A i = A j → i = j` (pairwise distinct, spelled out).
* "there exists a subset *S* of *X*"      ↦ `∃ S : Finset α, S ⊆ X ∧ …`.
* "with *n* − 1 elements"                 ↦ `S.card = n - 1` (natural subtraction; safe since `1 ≤ n`).
* "the sets *Aᵢ* ∩ *S* are all distinct"  ↦ `∀ i j, A i ∩ S = A j ∩ S → i = j`.
-/

namespace TuriMath.Bondy.B

/-- Bondy's theorem: `n` distinct subsets of an `n`-element set `X` stay distinct after
intersecting with a suitable `(n - 1)`-element subset `S` of `X`. -/
def Statement : Prop :=
  ∀ (α : Type) [DecidableEq α] (n : ℕ) (X : Finset α) (A : Fin n → Finset α),
    1 ≤ n →
    X.card = n →
    (∀ i, A i ⊆ X) →
    (∀ i j, A i = A j → i = j) →
    ∃ S : Finset α, S ⊆ X ∧ S.card = n - 1 ∧ ∀ i j, A i ∩ S = A j ∩ S → i = j

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- n = 1: X = {0}, A₁ = {0}. All hypotheses hold. -/
example :
    let X : Finset ℕ := {0}
    let A : Fin 1 → Finset ℕ := ![{0}]
    1 ≤ 1 ∧ X.card = 1 ∧ (∀ i, A i ⊆ X) ∧ (∀ i j, A i = A j → i = j) := by
  decide

/-- n = 3: X = {0,1,2}, A = ∅, {0}, {0,1}. All hypotheses hold. -/
example :
    let X : Finset ℕ := {0, 1, 2}
    let A : Fin 3 → Finset ℕ := ![∅, {0}, {0, 1}]
    1 ≤ 3 ∧ X.card = 3 ∧ (∀ i, A i ⊆ X) ∧ (∀ i j, A i = A j → i = j) := by
  decide

/-! ## Concrete checks -/

/-- n = 1 (the issue's check): X = {x}, A₁ = {x}; S = ∅ has 0 = 1 − 1 elements and works. -/
example :
    let X : Finset ℕ := {7}
    let A : Fin 1 → Finset ℕ := ![{7}]
    ∃ S ∈ X.powerset, S.card = 1 - 1 ∧ ∀ i j, A i ∩ S = A j ∩ S → i = j := by
  decide

/-- n = 3, A = {0}, {1}, {2} (singletons): S = {0, 1} works, since the traces are {0}, {1}, ∅. -/
example :
    let X : Finset ℕ := {0, 1, 2}
    let A : Fin 3 → Finset ℕ := ![{0}, {1}, {2}]
    ∃ S ∈ X.powerset, S.card = 3 - 1 ∧ ∀ i j, A i ∩ S = A j ∩ S → i = j := by
  decide

/-- n = 3, A = ∅, {0}, {0,1}: deleting 2 works (traces ∅, {0}, {0,1}), and the witness is checked. -/
example :
    let X : Finset ℕ := {0, 1, 2}
    let A : Fin 3 → Finset ℕ := ![∅, {0}, {0, 1}]
    ({0, 1} : Finset ℕ) ⊆ X ∧ ({0, 1} : Finset ℕ).card = 3 - 1 ∧
      ∀ i j, A i ∩ {0, 1} = A j ∩ {0, 1} → i = j := by
  decide

/-- The bound n − 1 is sharp: for the singletons {0}, {1}, {2} no 1-element S keeps them
distinct (two singletons always collapse to ∅). -/
example :
    let X : Finset ℕ := {0, 1, 2}
    let A : Fin 3 → Finset ℕ := ![{0}, {1}, {2}]
    ¬ ∃ S ∈ X.powerset, S.card = 3 - 2 ∧ ∀ i j, A i ∩ S = A j ∩ S → i = j := by
  decide

/-- Without "distinct" the conclusion can fail: A₁ = A₂ = ∅ in X = {0, 1}. -/
example :
    let X : Finset ℕ := {0, 1}
    let A : Fin 2 → Finset ℕ := ![∅, ∅]
    ¬ ∃ S ∈ X.powerset, S.card = 2 - 1 ∧ ∀ i j, A i ∩ S = A j ∩ S → i = j := by
  decide

end TuriMath.Bondy.B
