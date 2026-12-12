import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Integer estimates for the two endpoints of a missing cross edge.
The part sizes are r+z+e and r-z, where e is the parity of the order. -/
namespace JSP000840

lemma consecutive (x : ℤ) : 0 ≤ x * (x-1) := by
  rcases le_or_gt x 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

private lemma right_square (k z e : ℤ) (hk : 1 ≤ k) (hz : 0 ≤ z) (he : 0 ≤ e) :
    0 ≤ k^2 + k*(2*e*z-2*e+2*z^2-6*z-3) + 2*e^2 + 4*e + 4*z^2 + 8*z + 2 := by
  rcases eq_or_lt_of_le hz with h | h
  · subst z
    linarith only [consecutive (k-e-1), sq_nonneg e, he]
  · have a : 0 ≤ k * ((z-1)*(z-2) + e*(z-1)) :=
      mul_nonneg (by omega) (add_nonneg (by linarith only [consecutive (z-1)]) (mul_nonneg he (by omega)))
    linarith only [a, consecutive (k-3), sq_nonneg e, he, consecutive z, h]

private lemma left_square (h z e : ℤ) (hh : 1 ≤ h) (hz : 0 ≤ z) (he : 0 ≤ e) :
    0 ≤ h^2 + h*(2*e*z+2*e+2*z^2+2*z-3) + 2 := by
  have a : 0 ≤ h * (2*e*z+2*e+2*z^2+2*z) := by positivity
  linarith only [a, consecutive (h-1)]

private lemma last_square (k z e : ℤ) (hk : 1 ≤ k) (hz : 0 ≤ z) (he : 0 ≤ e) :
    0 ≤ k^2 + k*(4*e*z+4*z^2-6*z+1) +
      2*e^2*z^2+4*e*z^3-4*e*z^2+2*e*z+2*z^4-4*z^3+4*z^2-2 := by
  rcases eq_or_lt_of_le hz with h | h
  · subst z
    nlinarith
  · have a : 0 ≤ k * (2*e*z + (2*z-1)*(z-1)) := by
      have : 0 ≤ z-1 := by omega
      have : 0 ≤ 2*z-1 := by omega
      positivity
    have b : 0 ≤ 2*e^2*z^2 + 4*e*z^2*(z-1) + 2*e*z + 2*z^2*(z-1)^2 := by
      have : 0 ≤ z-1 := by omega
      positivity
    linarith only [a, b, consecutive k, consecutive z, h]

/-- An affine expression on the triangle w,v ≥ 0, w+v ≤ m
is nonnegative if it is nonnegative at all three vertices. -/
private lemma corners (a b c m w v : ℤ) (hw : 0 ≤ w) (hv : 0 ≤ v) (hm : w+v ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ a + b*m) (hc : 0 ≤ a + c*m) :
    0 ≤ a + b*w + c*v := by
  rcases le_total b c with h | h
  · rcases le_total 0 b with h' | h'
    · exact add_nonneg (add_nonneg ha (mul_nonneg h' hw)) (mul_nonneg (h'.trans h) hv)
    · linarith only [hb, mul_le_mul_of_nonpos_left hm h', mul_le_mul_of_nonneg_right h hv]
  · rcases le_total 0 c with h' | h'
    · exact add_nonneg (add_nonneg ha (mul_nonneg (h'.trans h) hw)) (mul_nonneg h' hv)
    · linarith only [hc, mul_le_mul_of_nonpos_left hm h', mul_le_mul_of_nonneg_right h hw]

set_option maxHeartbeats 800000 in
private lemma slack (h k d u z e w v : ℤ) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hz : 0 ≤ z) (he : 0 ≤ e)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hm : w+v ≤ d+z*(z+e)+2+e+u) :
    0 ≤ (2*d^2 + d*(4*e*z+4*e+4*u+4*z^2+6) +
      h^2 + h*(2*e*z+2*e+2*z^2+2*z-3) +
      k^2 + k*(2*e*z-2*e+2*z^2-6*z-3) +
      2*e^2*z^2+2*e^2*z+2*e^2+4*e*z^3+2*e*z^2+8*e*z+6*e+
      u*(2*e*z+2*e+2*z^2+2*z)+2*z^4+6*z^2+8*z+4) +
      2*(h-d-1)*w + 2*(k-d-1-2*z-e)*v := by
  apply corners _ _ _ _ _ _ hw hv hm
  · have hp : 0 ≤ 2*d^2 + d*(4*e*z+4*e+4*u+4*z^2+6) +
        2*e^2*z^2+2*e^2*z+4*e*z^3+2*e*z^2+8*e*z+2*e+
        u*(2*e*z+2*e+2*z^2+2*z)+2*z^4+2*z^2 := by positivity
    linarith only [hp, left_square h z e hh hz he, right_square k z e hk hz he]
  · have hp : 0 ≤ d*(2*h+2*e*z+2*e+2*u+2*z^2) +
        h*(4*e*z+4*e+4*z^2+2*z) + 2*e^2*z^2+2*e^2*z+4*e*z^3+2*e*z^2+6*e*z+
        u*(2*e*z+2*e+2*z^2+2*z)+2*z^4 := by positivity
    linarith only [hp, consecutive h, hh, mul_nonneg hu (sub_nonneg.mpr hh),
      right_square k z e hk hz he]
  · have ha : 0 ≤ d*(k-1+e*z+u+(z-1)^2) := by
      have := sub_nonneg.mpr hk
      positivity
    have hb := mul_nonneg hu (add_nonneg (add_nonneg (sub_nonneg.mpr hk)
      (mul_nonneg he hz)) (consecutive z))
    linarith only [ha, hb, left_square h z e hh hz he, last_square k z e hk hz he]

set_option maxHeartbeats 600000 in
lemma charge_estimate (r z e m t h k x y q c : ℤ)
    (hz : 0 ≤ z) (he : 0 ≤ e) (ht : t < r) (hr : m+z*(z+e)+3 ≤ r)
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hd : h+k ≤ m+1)
    (hx : x+h ≤ r-z) (hy : y+k ≤ r+z+e) (hxy : r ≤ x+y) (hq : 2*y ≤ q)
    (hc : 2*c ≤ 2*h*x + 2*k*y + h*(h-1) + k*(k-1) +
      (m-h-k+2)*(2*(t+m+z*(z+e))-2*x-2*y) + 4*(m-h-k+1)) :
    2*c + 2*z*(t+m+z*(z+e)) - (2*z+e)*q ≤ 2*r*(m+z*(z+e)) := by
  have hs := slack h k (m-h-k+1) (r-m-z*(z+e)-3) z e
    (r-z-x-h) (r+z+e-y-k) hh hk (by omega) (by omega) hz he (by omega) (by omega)
    (by linarith)
  have ht' : 0 ≤ (r-1-t)*(m-h-k+2+z) := mul_nonneg (by omega) (by omega)
  linarith only [hc, hs, ht', mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*z+e by omega)]

lemma light_estimate (r z e m t q c : ℤ)
    (hz : 0 ≤ z) (he : 0 ≤ e) (ht : t < r) (ht' : 0 ≤ t)
    (hr : m+z*(z+e)+3 ≤ r) (hm : 0 ≤ m) (hq : 0 ≤ q) (hc : c ≤ m*(r-1)) :
    2*c + 2*z*(t+m+z*(z+e)) - (2*z+e)*q ≤ 2*r*(m+z*(z+e)) := by
  rcases eq_or_lt_of_le hz with h | h
  · subst z
    linarith [mul_nonneg he hq]
  · have a := mul_nonneg (show 0 ≤ r-1 by omega)
      (add_nonneg (sq_nonneg (z-1)) (mul_nonneg hz he))
    have b := mul_nonneg (show 0 ≤ z-1 by omega) (show 0 ≤ r-1-m-z*(z+e) by omega)
    have d := mul_nonneg hz (show 0 ≤ r-1-t by omega)
    linarith only [hc, a, b, d, mul_nonneg (show 0 ≤ 2*z+e by omega) hq]

lemma defect_bound (r e t l : ℤ) (he : e = 0 ∨ e = 1) (ht : t < r ∨ r = 1)
    (ht' : 0 ≤ t) (hl : 0 ≤ l)
    (h : (2*r+1)*(2*(r*(r+e)+t)) - (2*r+e)*r*(r+1) ≤
      (2*r+e)*(r*(r+e)-l) + 6*(t*r-1)) :
    l+3 ≤ r := by
  have ha : 2*r*l ≤ (2*r-2)*t-6 := by
    rcases he with rfl | rfl <;> linarith
  rcases ht with ht | ht
  case inr => subst r; linarith
  by_contra! h'
  have hb : 0 ≤ (2*r-2)*(r-1-t) := mul_nonneg (by omega) (by omega)
  have hc : 0 ≤ 2*r*(l-r+2) := mul_nonneg (by omega) (by omega)
  linarith

end JSP000840
