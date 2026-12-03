import Theorems.Bondy.A

/-!
# Bondy's theorem: proof

Linear-algebra proof. Suppose no element `x ∈ X` can be deleted. Then for each `x` two of the sets
differ exactly in `x`, so the difference of their indicator vectors is `± e_x`. All these
differences lie in the span `W` of `v i - v i₀`, which has dimension `≤ n - 1`; but the `e_x`
span `ℚ^X` of dimension `n`. Contradiction.
-/

namespace TuriMath.Bondy

theorem main : A.Statement := by
  intro α _ n X hX A hA hinj
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, by simp, by simp, fun i => i.elim0⟩
  by_contra hcon
  push_neg at hcon
  let v : Fin n → (X → ℚ) := fun i y => if y.1 ∈ A i then 1 else 0
  let i0 : Fin n := ⟨0, hn⟩
  let s : Finset (X → ℚ) := (Finset.univ.erase i0).image (fun i => v i - v i0)
  let W : Submodule ℚ (X → ℚ) := Submodule.span ℚ (s : Set (X → ℚ))
  have hWi : ∀ i, v i - v i0 ∈ W := by
    intro i
    by_cases h : i = i0
    · subst h; simp
    · exact Submodule.subset_span (by
        simp only [s, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase]
        exact ⟨i, ⟨h, Finset.mem_univ _⟩, rfl⟩)
  have hWij : ∀ i j, v i - v j ∈ W := by
    intro i j
    have := W.sub_mem (hWi i) (hWi j)
    simpa using this
  have hle : Module.finrank ℚ W ≤ n - 1 := by
    refine (finrank_span_finset_le_card s).trans ?_
    refine (Finset.card_image_le).trans ?_
    simp
  have hbasis : ∀ x : X, Pi.single x (1 : ℚ) ∈ W := by
    intro x
    have hS : X.erase x.1 ⊆ X := Finset.erase_subset _ _
    have hSc : (X.erase x.1).card = n - 1 := by rw [Finset.card_erase_of_mem x.2, hX]
    have hni := hcon _ hS hSc
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hij, hne⟩ := hni
    have hAne : A i ≠ A j := fun h => hne (hinj h)
    have hoth : ∀ y ∈ X, y ≠ x.1 → (y ∈ A i ↔ y ∈ A j) := by
      intro y hy hyx
      have := congrArg (fun T => y ∈ T) hij
      simpa [hy, hyx] using this
    have hx : (x.1 ∈ A i ↔ ¬ x.1 ∈ A j) := by
      by_contra hc
      apply hAne
      ext y
      by_cases hy : y ∈ X
      · by_cases hyx : y = x.1
        · subst hyx; tauto
        · exact hoth y hy hyx
      · exact ⟨fun h => absurd (hA i h) hy, fun h => absurd (hA j h) hy⟩
    have hmem := hWij i j
    by_cases hxi : x.1 ∈ A i
    · have : v i - v j = Pi.single x 1 := by
        ext y
        by_cases hyx : y = x
        · subst hyx; simp [v, hxi, hx.1 hxi]
        · have := hoth y.1 y.2 (fun h => hyx (Subtype.ext h))
          simp [v, hyx, Pi.single_apply, this]
      rwa [this] at hmem
    · have hxj : x.1 ∈ A j := by by_contra h; exact hxi (hx.2 h)
      have : v i - v j = -Pi.single x 1 := by
        ext y
        by_cases hyx : y = x
        · subst hyx; simp [v, hxi, hxj]
        · have := hoth y.1 y.2 (fun h => hyx (Subtype.ext h))
          simp [v, hyx, Pi.single_apply, this]
      rw [this] at hmem
      simpa using W.neg_mem hmem
  have htop : W = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [pi_eq_sum_univ f]
    refine W.sum_mem fun x _ => ?_
    have := W.smul_mem (f x) (hbasis x)
    convert this using 1
    ext y; simp [Pi.single_apply, eq_comm]
  have : Module.finrank ℚ W = n := by
    rw [htop, finrank_top]; simp [Module.finrank_fintype_fun_eq_card, hX]
  omega

end TuriMath.Bondy
