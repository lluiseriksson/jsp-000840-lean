import JSP000840.Loss
import JSP000840.Arithmetic

/-! The maximum-cut proof. A counterexample forces the cut to be nearly
complete. In that range, the two types of missing-edge estimates apply. -/
open Finset SimpleGraph
open scoped Classical
namespace JSP000840
variable {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V)

omit [Fintype V] in
private lemma one_degree {y : V} (hy : y ∈ B) :
    2 * deg G B y ≤ vol G B B := by
  have h := subset_deg G B (S := {y}) (singleton_subset_iff.mpr hy)
  simpa [vol] using h

omit [Fintype V] in
private lemma one_hole {x y : V} (hy : y ∈ B) (hxy : ¬ G.Adj x y) :
    1 ≤ holes G B x := by
  have h : 0 ≤ holes G (B.erase y) x := sum_nonneg fun _ _ => gap_nn _ _ _
  rw [holes_erase G B hy hxy] at h
  omega

private lemma cut_loss (hc : MaxCut G A B) (r z e t : ℤ)
    (hz : 0 ≤ z) (he : 0 ≤ e) (ht : t < r) (ht' : 0 ≤ t)
    (ha : (A.card : ℤ) = r+z+e) (hb : (B.card : ℤ) = r-z)
    (hr : missing G A B+z*(z+e)+3 ≤ r)
    (hp : vol G A A + vol G B B = 2*(t+missing G A B+z*(z+e))) :
    2*(loss G A B + loss G B A) + 2*z*(t+missing G A B+z*(z+e)) -
      (2*z+e)*vol G B B ≤ 2*r*(missing G A B+z*(z+e)) := by
  by_cases h : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y → deg G A x + deg G B y < r
  · exact light_estimate _ _ _ _ _ _ _ hz he ht ht' hr (missing_nn G A B)
      (vol_nn G B B) (small_loss G A B r h)
  push Not at h
  obtain ⟨x,hx,y,hy,hxy,hs⟩ := h
  have hyx := mt Adj.symm hxy
  have hu := large_loss G A B hx hy hxy
  have hv := large_loss G B A hy hx hyx
  rw [missing_symm G B A] at hv
  apply charge_estimate r z e _ t (holes G B x) (holes G A y) (deg G A x) (deg G B y)
    _ _ hz he ht hr (one_hole G B hy hxy) (one_hole G A hx hyx) _ _ _ hs
    (one_degree G B hy)
  · linarith only [hu, hv, congrArg (fun a => (missing G A B-holes G B x-holes G A y+2)*a) hp]
  · linarith [residual G A B hx hy hxy, missing_nn G (A.erase x) (B.erase y)]
  · rw [holes_eq]; linarith [MaxCut.local_bound G A B hc hx]
  · rw [holes_eq]; linarith [MaxCut.local_bound G B A (MaxCut.symm G A B hc) hy]

/-- The order is 2r+e and the edge count is r(r+e)+t. -/
theorem cut_theorem (r e t : ℤ) (he : e = 0 ∨ e = 1) (ht : t < r ∨ r = 1) (ht' : 0 ≤ t)
    (hn : (Fintype.card V : ℤ) = 2*r+e) (hm : (G.edgeFinset.card : ℤ) = r*(r+e)+t) :
    t*r ≤ ((G.cliqueFinset 3).card : ℤ) := by
  by_contra! h
  obtain ⟨A,B,hc,hle⟩ := maxCut_exists G
  have hab : (A.card : ℤ) + B.card = 2*r+e := by
    rw [hc.1, ← Nat.cast_add, card_add_card_compl]; exact hn
  let z := r - (B.card : ℤ)
  have hz : 0 ≤ z := by dsimp [z]; omega
  have ha : (A.card : ℤ) = r+z+e := by dsimp [z]; omega
  have hb : (B.card : ℤ) = r-z := by dsimp [z]; omega
  have hm' : vol G A B = r*(r+e)-(missing G A B+z*(z+e)) := by
    rw [missing_eq, ha, hb]; ring
  have he' : 0 ≤ e := by omega
  have hr : missing G A B+z*(z+e)+3 ≤ r := by
    have hu := MaxCut.average G A B hc r
    rw [hn, hm, hm'] at hu
    apply defect_bound _ _ _ _ he ht ht' (add_nonneg (missing_nn G A B)
      (mul_nonneg hz (add_nonneg hz he')))
    linarith [show ((G.cliqueFinset 3).card : ℤ) ≤ t*r-1 by omega]
  have ht : t < r := by
    have := add_nonneg (missing_nn G A B) (mul_nonneg hz (add_nonneg hz he'))
    omega
  have hp := MaxCut.total G A B hc
  rw [hm, hm'] at hp
  have hs : vol G A A + vol G B B = 2*(t+missing G A B+z*(z+e)) := by linarith
  have hu := cut_loss G A B hc r z e t hz he' ht ht' ha hb hr hs
  have hA := loss_bound G A B
  have hB := loss_bound G B A
  rw [hb] at hA
  rw [ha] at hB
  have hw := congrArg (fun a => (r-z)*a) hs
  linarith only [h, hu, hw, hA, hB, MaxCut.triangles G A B hc]

end JSP000840
