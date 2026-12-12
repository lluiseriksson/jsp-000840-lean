import JSP000840.Reduction
import Mathlib.Basic.Real.Basic

/-! Erdős problem 1010 and the two historical special cases. -/
open SimpleGraph
open scoped Classical
namespace JSP000840

/-- The triangle bound of Lovász and Simonovits, and Khadzhiivanov and Nikiforov. -/
theorem erdos_1010 : ∀ n t : ℕ, t < n / 2 → ∀ G : SimpleGraph (Fin n),
    G.edgeFinset.card = n ^ 2 / 4 + t → t * (n / 2) ≤ (G.cliqueFinset 3).card := by
  intro n t ht G hm
  rw [← triangle_eq]
  exact supersaturation n t (.inl ht) (Fintype.card_fin n) G (by rw [edge_eq, hm])

/-- Rademacher's bound, including the orders below four. -/
theorem erdos_1010.variants.rademacher : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.edgeFinset.card = n ^ 2 / 4 + 1 → n / 2 ≤ (G.cliqueFinset 3).card := by
  intro n G hm
  by_cases h : n/2 = 0
  · simp [h]
  rw [← triangle_eq]
  simpa using supersaturation n 1 (by omega) (Fintype.card_fin n) G (by rw [edge_eq, hm])

/-- The original linear range follows, for example with constant one quarter. -/
theorem erdos_1010.variants.erdos : ∃ c : ℝ, 0 < c ∧ ∀ n t : ℕ, t < c * n →
    ∀ G : SimpleGraph (Fin n), G.edgeFinset.card = n ^ 2 / 4 + t →
      t * (n / 2) ≤ (G.cliqueFinset 3).card := by
  refine ⟨1/4, by norm_num, ?_⟩
  intro n t ht G hm
  by_cases h : t = 0
  · simp [h]
  have h' : (4 : ℝ) * t < n := by linarith
  have : 4*t < n := by exact_mod_cast h'
  exact erdos_1010 n t (by omega) G hm

end JSP000840
