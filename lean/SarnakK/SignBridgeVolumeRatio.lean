module

public import SarnakK.SignBridgeNetCount

/-!
# A linear bound for the loss in the pair count
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

theorem expanded_pow (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (1+6*x)^m ≤ 1 + (7^m-1)*x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : 0 ≤ (7^m-1)*x := mul_nonneg (sub_nonneg.mpr
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 7))) hx
    rw [pow_succ,pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (show 1+6*x ≤ 7 by linarith) h]

def slope (d : ℕ) : ℝ := 7^(2*d)

theorem volume_ratio (d : ℕ) {N D q m : ℝ} (hN : 0 < N) (hD : 0 ≤ D) (hD' : D ≤ N)
    (hq : 0 ≤ q) (hm : N ≤ m) (he : q = m+2*D) :
    (q+4*D)^d * q^d ≤ (1 + slope d * (D/N)) * (m^d*m^d) := by
  let x := D/N
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := (div_le_one hN).mpr hD'
  have hr : q+4*D ≤ (1+6*x)*m := by
    have h := mul_le_mul_of_nonneg_left hm hx
    rw [show x*N = D from div_mul_cancel₀ D hN.ne'] at h
    linarith
  have hm' := hN.trans_le hm
  calc
    _ ≤ (q+4*D)^d * (q+4*D)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq (by linarith) _) (by positivity)
    _ = (q+4*D)^(2*d) := by rw [two_mul,pow_add]
    _ ≤ ((1+6*x)*m)^(2*d) := pow_le_pow_left₀ (by positivity) hr _
    _ = (1+6*x)^(2*d) * (m^d*m^d) := by rw [mul_pow,← pow_add,← two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((expanded_pow _ hx hx').trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hx) _))
        (by positivity)

theorem count_ratio (d : ℕ) {N D q m X Y c b z : ℝ}
    (hN : 0 < N) (hD : 0 ≤ D) (hD' : D ≤ N) (hq : 0 ≤ q)
    (hm : N ≤ m) (he : q = m+2*D)
    (hc : 0 < c) (hb : 0 < b) (hX : m^d ≤ X*c) (hY : m^d ≤ Y*b)
    (hz : z*(c*b) ≤ (q+4*D)^d) :
    z*q^d ≤ (1 + slope d * (D/N)) * (X*Y) := by
  have hm' := hN.trans_le hm
  have hp : 0 ≤ 1 + slope d * (D/N) := by unfold slope; positivity
  refine le_of_mul_le_mul_right ?_ (mul_pos hc hb)
  calc
    _ = z*(c*b)*q^d := by ring
    _ ≤ (q+4*D)^d * q^d := mul_le_mul_of_nonneg_right hz (by positivity)
    _ ≤ _ := volume_ratio d hN hD hD' hq hm he
    _ ≤ (1 + slope d * (D/N)) * ((X*c)*(Y*b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hX hY (by positivity)
        ((by positivity : 0 ≤ m^d).trans hX)) hp
    _ = _ := by ring

end SarnakK.DifferenceLaw
