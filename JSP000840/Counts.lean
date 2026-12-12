import JSP000840.Defs

/-! Ordered edge and triangle counts. All sums use integers to allow subtraction. -/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace JSP000840

variable {V : Type} (G : SimpleGraph V) (A B C : Finset V)

def adj (x y : V) : ℤ := if G.Adj x y then 1 else 0
def deg (x : V) := ∑ y ∈ A, adj G x y
def vol := ∑ x ∈ A, deg G B x
def tri := ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, adj G x y * adj G x z * adj G y z

lemma adj_symm (x y : V) : adj G x y = adj G y x := by simp [adj, adj_comm]
lemma adj_nn (x y : V) : 0 ≤ adj G x y := by unfold adj; split <;> simp
lemma adj_le (x y : V) : adj G x y ≤ 1 := by unfold adj; split <;> simp
@[simp] lemma adj_self (x : V) : adj G x x = 0 := by simp [adj]

lemma deg_nn (x : V) : 0 ≤ deg G A x := sum_nonneg fun _ _ => adj_nn _ _ _
lemma vol_nn : 0 ≤ vol G A B := sum_nonneg fun _ _ => deg_nn _ _ _
lemma vol_symm : vol G A B = vol G B A := by
  unfold vol deg
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => adj_symm _ _ _

lemma vol_split {S T U : Finset V}
    (h : ∀ f : V → ℤ, ∑ i ∈ S, f i = ∑ i ∈ T, f i + ∑ i ∈ U, f i) :
    vol G S A = vol G T A + vol G U A := h _

lemma inside_split {S T U : Finset V}
    (h : ∀ f : V → ℤ, ∑ i ∈ S, f i = ∑ i ∈ T, f i + ∑ i ∈ U, f i) :
    vol G S S = vol G T T + vol G U U + 2 * vol G T U := by
  rw [vol_split G S h, vol_symm G T S, vol_symm G U S, vol_split G T h,
    vol_split G U h, vol_symm G U T]
  ring

lemma tri_swap : tri G A B C = tri G B A C := by
  unfold tri
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  rw [adj_symm G x y]
  ring

lemma tri_flip : tri G A B C = tri G A C B := by
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  rw [adj_symm G y z]
  ring

lemma tri_nn : 0 ≤ tri G A B C := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (adj_nn _ _ _) (adj_nn _ _ _)) (adj_nn _ _ _)

variable [Fintype V]

lemma vol_total : vol G univ univ = 2 * (G.edgeFinset.card : ℤ) := by
  have hd (x : V) : deg G univ x = (G.degree x : ℤ) := by
    rw [← card_neighborFinset_eq_degree]
    have h : G.neighborFinset x = univ.filter (G.Adj x) := by ext; simp
    rw [h, deg]
    simp [adj, sum_boole]
  unfold vol
  simp_rw [hd]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma six {s : Finset V} (hs : G.IsNClique 3 s) :
    (∑ x : V, ∑ y : V, ∑ z : V,
      if ({x,y,z} : Finset V) = s then (1 : ℤ) else 0) = 6 := by
  have hc := hs.card_eq
  have distinct (x y z : V) (he : ({x,y,z} : Finset V) = s) :
      x ∈ s ∧ y ∈ s.erase x ∧ z ∈ (s.erase x).erase y := by
    rw [← he] at hc ⊢
    have hxy : x ≠ y := by rintro rfl; simp at hc; grind
    have hxz : x ≠ z := by rintro rfl; simp at hc; grind
    have hyz : y ≠ z := by rintro rfl; simp at hc; grind
    simp [hxy.symm, hxz.symm, hyz.symm]
  let f (x y z : V) : ℤ := if ({x,y,z} : Finset V) = s then 1 else 0
  have inner (x) (hx : x ∈ s) (y) (hy : y ∈ s.erase x) : ∑ z, f x y z = 1 := by
    rw [← sum_subset (subset_univ ((s.erase x).erase y)) (f := f x y) (by
      intro z _ hz
      exact ite_eq_right fun he => hz (distinct x y z he).2.2)]
    have he (z) (hz : z ∈ (s.erase x).erase y) : f x y z = 1 := by
      obtain ⟨hzy,hz⟩ := mem_erase.mp hz
      obtain ⟨hzx,hz⟩ := mem_erase.mp hz
      obtain ⟨hyx,hy⟩ := mem_erase.mp hy
      apply ite_eq_left
      apply eq_of_subset_of_card_le
      · intro i hi; simp only [mem_insert, mem_singleton] at hi; grind
      · simp [hc, hyx.symm, hzx.symm, hzy.symm]
    rw [sum_congr rfl he]
    simp [card_erase_of_mem hy, card_erase_of_mem hx, hc]
  have middle (x) (hx : x ∈ s) : ∑ y, ∑ z, f x y z = 2 := by
    rw [← sum_subset (subset_univ (s.erase x)) (f := fun y => ∑ z, f x y z) (by
      intro y _ hy
      exact sum_eq_zero fun z _ => ite_eq_right fun he => hy (distinct x y z he).2.1)]
    rw [sum_congr rfl (inner x hx)]
    simp [card_erase_of_mem hx, hc]
  change ∑ x, ∑ y, ∑ z, f x y z = 6
  rw [← sum_subset (subset_univ s) (f := fun x => ∑ y, ∑ z, f x y z) (by
    intro x _ hx
    exact sum_eq_zero fun y _ => sum_eq_zero fun z _ =>
      ite_eq_right fun he => hx (distinct x y z he).1)]
  rw [sum_congr rfl middle]
  simp [hc]

lemma tri_total : tri G univ univ univ = 6 * ((G.cliqueFinset 3).card : ℤ) := by
  have h (x y z : V) : adj G x y * adj G x z * adj G y z =
      ∑ s ∈ G.cliqueFinset 3, if ({x,y,z} : Finset V) = s then (1 : ℤ) else 0 := by
    simp only [sum_ite_eq, mem_cliqueFinset_iff]
    have hc : G.IsNClique 3 ({x,y,z} : Finset V) ↔ G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
      refine ⟨fun h => ?_, fun h => is3Clique_triple h.1 h.2.1 h.2.2⟩
      have hh := h.card_eq
      have hxy : x ≠ y := by rintro rfl; simp at hh; grind
      have hxz : x ≠ z := by rintro rfl; simp at hh; grind
      have hyz : y ≠ z := by rintro rfl; simp at hh; grind
      exact ⟨h.1 (by simp) (by simp) hxy, h.1 (by simp) (by simp) hxz,
        h.1 (by simp) (by simp) hyz⟩
    simp only [hc]
    unfold adj
    split_ifs <;> simp_all
  unfold tri
  simp_rw [h]
  conv_lhs =>
    enter [2,x,2,y]
    rw [sum_comm]
  conv_lhs =>
    enter [2,x]
    rw [sum_comm]
  rw [sum_comm]
  rw [sum_congr rfl (fun s hs => six G (mem_cliqueFinset_iff.mp hs))]
  simp [mul_comm]

end JSP000840
