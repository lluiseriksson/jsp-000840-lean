import JSP000840.Cut

/-! A missing cross edge can prevent triangles at either endpoint. -/
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace JSP000840

variable {V : Type} (G : SimpleGraph V) (A B : Finset V)

def gap (x y : V) := 1 - adj G x y
def holes (x : V) := ∑ y ∈ B, gap G x y
def missing := ∑ x ∈ A, holes G B x
def loss := ∑ x ∈ A, holes G B x * deg G A x

lemma gap_nn (x y : V) : 0 ≤ gap G x y := sub_nonneg.mpr (adj_le _ _ _)
lemma gap_symm (x y : V) : gap G x y = gap G y x := by rw [gap, gap, adj_symm]
lemma holes_eq (x : V) : holes G B x = (B.card : ℤ) - deg G B x := by
  simp [holes, gap, sum_sub_distrib, deg]
lemma missing_eq : missing G A B = (A.card : ℤ) * B.card - vol G A B := by
  simp [missing, holes_eq, sum_sub_distrib, vol]
lemma missing_symm : missing G A B = missing G B A := by
  rw [missing_eq, missing_eq, vol_symm, mul_comm]
lemma missing_nn : 0 ≤ missing G A B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => gap_nn _ _ _

lemma loss_bound :
    B.card * vol G A A - 2 * loss G A B ≤ tri G A A B := by
  have h : (∑ x ∈ A, ∑ y ∈ A, ((B.card : ℤ) * adj G x y -
      holes G B x * adj G x y - holes G B y * adj G y x)) ≤ tri G A A B := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rw [adj_symm G y x, holes, holes, sum_mul, sum_mul,
      show (B.card : ℤ) * adj G x y = ∑ _ ∈ B, adj G x y by simp,
      ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun z _ => ?_
    unfold gap adj
    split_ifs <;> norm_num
  have he : (∑ x ∈ A, ∑ y ∈ A, holes G B y * adj G y x) = loss G A B := by
    rw [sum_comm]
    simp only [loss, deg, mul_sum]
  simp only [sum_sub_distrib] at h
  rw [he] at h
  rw [two_mul]
  simp only [vol, loss, deg, mul_sum] at h ⊢
  linarith

lemma loss_pair :
    loss G A B + loss G B A =
      ∑ x ∈ A, ∑ y ∈ B, gap G x y * (deg G A x + deg G B y) := by
  simp only [loss, holes, sum_mul, mul_add, sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [gap_symm]

lemma small_loss (r : ℤ)
    (h : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y → deg G A x + deg G B y < r) :
    loss G A B + loss G B A ≤ missing G A B * (r-1) := by
  rw [loss_pair]
  simp only [missing, holes, sum_mul]
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  by_cases e : G.Adj x y
  · simp [gap, adj, e]
  · exact mul_le_mul_of_nonneg_left (by have := h x hx y hy e; omega) (gap_nn _ _ _)

lemma deg_upper {x : V} (hx : x ∈ A) : deg G A x ≤ (A.card : ℤ) - 1 := by
  have h := sum_le_card_nsmul (A.erase x) (adj G x) 1 (fun _ _ => adj_le _ _ _)
  have he := sum_erase_add A (adj G x) hx
  have hc := card_erase_add_one hx
  simp only [adj_self, add_zero] at he
  rw [he, nsmul_eq_mul, mul_one] at h
  unfold deg
  omega

/-- The sum of internal degrees on a subset counts an edge at most once,
except for the edges with both endpoints in the subset. -/
lemma subset_deg {S : Finset V} (hs : S ⊆ A) :
    2 * vol G S A ≤ vol G A A + (S.card : ℤ) * (S.card - 1 : ℤ) := by
  have h (f : V → ℤ) : ∑ i ∈ A, f i = ∑ i ∈ A \ S, f i + ∑ i ∈ S, f i :=
    (sum_sdiff hs).symm
  have he := inside_split G h
  have hv := vol_split G S h
  rw [vol_symm G A S] at hv
  have hh : vol G S S ≤ (S.card : ℤ) * (S.card - 1 : ℤ) := by
    simpa [vol] using sum_le_card_nsmul S (deg G S) ((S.card : ℤ)-1) (fun _ hi => deg_upper G S hi)
  linarith [vol_nn G (A \ S) (A \ S)]

lemma pair_deg {x z : V} (hx : x ∈ A) (hz : z ∈ A) (hne : z ≠ x) :
    2 * deg G A z ≤ vol G A A - 2 * deg G A x + 2 := by
  have h := subset_deg G A (S := {z,x}) (by
    intro i hi; simp only [mem_insert, mem_singleton] at hi; grind)
  simp [vol, hne] at h
  unfold vol
  linarith

lemma star_bound (y : V) :
    2 * (∑ z ∈ A, gap G z y * deg G A z) ≤
      vol G A A + holes G A y * (holes G A y - 1) := by
  have h := subset_deg G A (filter_subset (fun z => ¬ G.Adj y z) A)
  have he : holes G A y = ((A.filter fun z => ¬ G.Adj y z).card : ℤ) := by
    rw [holes, ← sum_boole]
    exact sum_congr rfl fun z _ => by unfold gap adj; split_ifs <;> simp_all
  rw [he]
  refine le_trans (le_of_eq ?_) h
  rw [vol, sum_filter]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [gap_symm]
  by_cases e : G.Adj y z <;> simp [gap, adj, e]

lemma holes_erase {x y : V} (hy : y ∈ B) (hxy : ¬ G.Adj x y) :
    holes G (B.erase y) x = holes G B x - 1 := by
  have h := sum_erase_add B (gap G x) hy
  rw [show gap G x y = 1 by simp [gap, adj, hxy]] at h
  unfold holes
  linarith

lemma residual {x y : V} (hx : x ∈ A) (hy : y ∈ B) (hxy : ¬ G.Adj x y) :
    missing G (A.erase x) (B.erase y) =
      missing G A B - holes G B x - holes G A y + 1 := by
  have h := sum_erase_add A (holes G (B.erase y)) hx
  have g := sum_erase_add B (holes G A) hy
  change missing G (A.erase x) (B.erase y) + _ = missing G A (B.erase y) at h
  change missing G (B.erase y) A + _ = missing G B A at g
  rw [missing_symm G (B.erase y), missing_symm G B] at g
  linarith [holes_erase G B hy hxy]

/-- Separate the star at y, the remaining pairs at x, and the pairs
avoiding both endpoints. Count internal edges in the last group using
the two-vertex case of the subset inequality. -/
lemma large_loss {x y : V} (hx : x ∈ A) (hy : y ∈ B) (hxy : ¬ G.Adj x y) :
    2 * loss G A B ≤
      2 * holes G B x * deg G A x + holes G A y * (holes G A y - 1) +
      (missing G A B - holes G B x - holes G A y + 2) * (vol G A A - 2 * deg G A x) +
      2 * (missing G A B - holes G B x - holes G A y + 1) := by
  have he : loss G A B = (∑ z ∈ A, gap G z y * deg G A z) +
      ∑ z ∈ A, holes G (B.erase y) z * deg G A z := by
    rw [loss, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [← add_mul, add_comm, holes, holes, sum_erase_add _ _ hy]
  rw [he, ← sum_erase_add A (fun z => holes G (B.erase y) z * deg G A z) hx,
    holes_erase G B hy hxy]
  have hb : 2 * (∑ z ∈ A.erase x, holes G (B.erase y) z * deg G A z) ≤
      missing G (A.erase x) (B.erase y) * (vol G A A - 2 * deg G A x + 2) := by
    rw [missing, sum_mul, mul_sum]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (pair_deg G A hx hz hne)
      (sum_nonneg fun _ _ => gap_nn _ _ _)
  rw [residual G A B hx hy hxy] at hb
  linarith [star_bound G A y]

end JSP000840
