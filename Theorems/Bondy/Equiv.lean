import Theorems.Bondy.A
import Theorems.Bondy.B

namespace TuriMath.Bondy

/-- Statements A and B agree. A has no `1 ≤ n` hypothesis; for `n = 0` its conclusion is
trivial (`S = ∅`), so B (which assumes `1 ≤ n`) implies A. -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro h α _ n X A' hn hX hsub hinj
    obtain ⟨S, hS, hc, hi⟩ := h α n X hX A' hsub (fun i j hij => hinj i j hij)
    exact ⟨S, hS, hc, fun i j hij => hi hij⟩
  · intro h α _ n X hX A' hsub hinj
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨∅, by simp, by simp, fun i => i.elim0⟩
    · obtain ⟨S, hS, hc, hi⟩ := h α n X A' hn hX hsub (fun i j hij => hinj hij)
      exact ⟨S, hS, hc, fun i j hij => hi i j hij⟩

end TuriMath.Bondy
