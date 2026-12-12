import JSP000840.Counts

/-! Maximum cuts and the average cut obtained from a vertex neighborhood. -/
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace JSP000840

variable {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V)

def MaxCut : Prop := B = Aᶜ ∧ ∀ S, vol G S Sᶜ ≤ vol G A B

lemma maxCut_exists : ∃ A B, MaxCut G A B ∧ B.card ≤ A.card := by
  obtain ⟨S, _, h⟩ := exists_max_image univ (fun S : Finset V => vol G S Sᶜ) univ_nonempty
  rcases le_total Sᶜ.card S.card with h' | h'
  · exact ⟨S, Sᶜ, ⟨rfl, fun T => h T (mem_univ _)⟩, h'⟩
  · exact ⟨Sᶜ, S, ⟨by simp, fun T => by rw [vol_symm G Sᶜ]; exact h T (mem_univ _)⟩, h'⟩

lemma MaxCut.symm (h : MaxCut G A B) : MaxCut G B A :=
  ⟨by simp [h.1], fun S => by rw [vol_symm G B A]; exact h.2 S⟩

lemma MaxCut.local_bound (h : MaxCut G A B) {x : V} (hx : x ∈ A) :
    deg G A x ≤ deg G B x := by
  obtain ⟨rfl, h⟩ := h
  have he : (A.erase x)ᶜ = insert x Aᶜ := by ext; simp
  specialize h (A.erase x)
  rw [he, vol_symm G _ (insert x Aᶜ), vol, sum_insert (by simpa using hx)] at h
  have h₁ : deg G (A.erase x) x = deg G A x := by
    simpa [deg] using sum_erase_add A (adj G x) hx
  have h₂ := sum_erase_add A (deg G Aᶜ) hx
  change vol G (A.erase x) Aᶜ + deg G Aᶜ x = vol G A Aᶜ at h₂
  rw [vol_symm G (A.erase x)] at h₂
  change deg G (A.erase x) x + vol G Aᶜ (A.erase x) ≤ vol G A Aᶜ at h
  linarith

lemma MaxCut.total (h : MaxCut G A B) :
    vol G A A + vol G B B + 2 * vol G A B = 2 * (G.edgeFinset.card : ℤ) := by
  rw [← vol_total]
  exact (inside_split G (S := univ) (T := A) (U := B)
    (fun f => by rw [h.1]; exact (sum_add_sum_compl A f).symm)).symm

lemma MaxCut.triangles (h : MaxCut G A B) :
    tri G A A B + tri G B B A ≤ 2 * ((G.cliqueFinset 3).card : ℤ) := by
  have hs (S T : Finset V) : tri G univ S T = tri G A S T + tri G B S T := by
    rw [h.1]; exact (sum_add_sum_compl A _).symm
  have ht (S T : Finset V) : tri G S univ T = tri G S A T + tri G S B T := by
    rw [tri_swap, hs, tri_swap G A, tri_swap G B]
  have hu (S T : Finset V) : tri G S T univ = tri G S T A + tri G S T B := by
    rw [tri_flip, ht, tri_flip G S A, tri_flip G S B]
  have he := tri_total G
  rw [hs, ht, ht, hu, hu, hu, hu, tri_swap G B A A, tri_flip G A B A,
    tri_swap G A B B, tri_flip G B A B] at he
  linarith [tri_nn G A A A, tri_nn G B B B]

private lemma neighborhood_sum :
    ∑ x, vol G (G.neighborFinset x) univ = ∑ x, deg G univ x ^ 2 := by
  have he (x : V) : G.neighborFinset x = univ.filter (G.Adj x) := by ext; simp
  unfold vol
  simp_rw [he, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sq, show deg G univ y = ∑ x, adj G y x from rfl, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [adj_symm G y x]
  simp [adj, ite_mul]

private lemma neighborhood_tri :
    ∑ x, vol G (G.neighborFinset x) (G.neighborFinset x) =
      6 * ((G.cliqueFinset 3).card : ℤ) := by
  rw [← tri_total]
  refine sum_congr rfl fun x _ => ?_
  have he : G.neighborFinset x = univ.filter (G.Adj x) := by ext; simp
  rw [he, vol]
  simp only [deg, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y
  · simp [h, adj]
    exact sum_congr rfl fun z _ => by split_ifs <;> rfl
  · simp [h, adj]

/-- Every neighborhood defines a cut. Summing their sizes gives the degree
square sum minus six times the number of triangles. -/
lemma MaxCut.average (h : MaxCut G A B) (r : ℤ) :
    (2*r+1) * (2 * (G.edgeFinset.card : ℤ)) - (Fintype.card V : ℤ)*r*(r+1) ≤
      (Fintype.card V : ℤ) * vol G A B + 6 * ((G.cliqueFinset 3).card : ℤ) := by
  have h₁ : ∑ x, vol G (G.neighborFinset x) univ ≤
      ∑ x, (vol G A B + vol G (G.neighborFinset x) (G.neighborFinset x)) := by
    refine sum_le_sum fun x _ => ?_
    let S := G.neighborFinset x
    have e := vol_split G S (S := univ) (T := S) (U := Sᶜ)
      fun f => (sum_add_sum_compl S f).symm
    rw [vol_symm G univ, vol_symm G Sᶜ] at e
    change vol G S univ ≤ vol G A B + vol G S S
    linarith [h.2 S]
  rw [neighborhood_sum, sum_add_distrib, neighborhood_tri, sum_const,
    card_univ, nsmul_eq_mul] at h₁
  have h₂ : ∑ x, ((2*r+1)*deg G univ x - r*(r+1)) ≤ ∑ x, deg G univ x ^ 2 := by
    refine sum_le_sum fun x _ => ?_
    rcases le_or_gt (deg G univ x) r with hl | hl
    · nlinarith
    · have : r+1 ≤ deg G univ x := by omega
      nlinarith
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h₂
  rw [← vol_total, vol]
  linarith

end JSP000840
