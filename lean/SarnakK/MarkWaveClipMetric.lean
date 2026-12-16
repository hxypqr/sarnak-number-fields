module

public import SarnakK.MarkWaveLawGrowth
public import SarnakK.MarkWaveGauge

/-!
# A coordinate lower bound for the maximal gauge metric

The test function clips the norm of the coordinates at one. For a
small increment one endpoint lies in the unit box whenever the
clipped values differ. Inverting that increment if needed gives
a uniform Lipschitz constant independent of the endpoints.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.CoordinateLaws
open NumberField Malcev
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {G : Type} [Group G] {X : G → I → ℝ}
    {r s D : ℕ} {x y : G}

local notation "B" => lawCost r s D
local notation "C" => MarkWave.conjugateCost r s D

theorem increment (h : CoordinateLaws s D X) (hr : Fintype.card I ≤ r)
    (hx : ‖X x‖ ≤ 1) (hy : ‖X y‖ ≤ 1) :
    ‖X (x*y)-X y‖ ≤ (C:ℝ) * ‖X x‖ := by
  have hb : 1 ≤ (B:ℝ) := by exact_mod_cast lawCost_pos r s D
  have hz : ‖X 1‖ ≤ 1 := by rw [h.zero,norm_zero]; exact zero_le_one
  have hh := h.product_lip hr le_rfl hx hy hz hy (δ := ‖X x‖)
    (by rw [h.zero,sub_zero]) (by rw [sub_self,norm_zero]; positivity)
  rw [one_mul,one_pow,mul_one] at hh
  have hc : B ≤ C := (Nat.le_mul_of_pos_right _ (pow_pos (lawCost_pos r s D) s)).trans
    (Nat.le_mul_of_pos_right _ (lawCost_pos r s D))
  exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (norm_nonneg _))

theorem reverse_increment (h : CoordinateLaws s D X) (hr : Fintype.card I ≤ r)
    (hx : ‖X x‖ ≤ 1) (hy : ‖X y‖ ≤ 1) :
    ‖X (x⁻¹*y)-X y‖ ≤ (C:ℝ) * ‖X x‖ := by
  have hb : 1 ≤ (B:ℝ) := by exact_mod_cast lawCost_pos r s D
  have hz : ‖X 1‖ ≤ 1 := by rw [h.zero,norm_zero]; exact zero_le_one
  have hi := h.inverse hr le_rfl hx
  rw [one_pow,mul_one] at hi
  have h₁ := h.inverse_lip hr le_rfl hx hz le_rfl
  rw [inv_one,h.zero,sub_zero,sub_zero,one_pow,mul_one] at h₁
  have hh := h.product_lip hr hb hi (hy.trans hb) (hz.trans hb) (hy.trans hb)
    (δ := (B:ℝ)*‖X x‖) (by rw [h.zero,sub_zero]; exact h₁) (by rw [sub_self,norm_zero]; positivity)
  rw [one_mul] at hh
  simpa only [MarkWave.conjugateCost,Nat.cast_mul,Nat.cast_pow,mul_assoc] using hh

theorem clip (h : CoordinateLaws s D X) (hr : Fintype.card I ≤ r) (x y : G) :
    |min 1 ‖X x‖-min 1 ‖X y‖| ≤ (C:ℝ) * min 1 ‖X (x*y⁻¹)‖ := by
  by_cases hz : ‖X (x*y⁻¹)‖ ≤ 1
  · rw [min_eq_right hz]
    have ht : |min 1 ‖X x‖-min 1 ‖X y‖| ≤ ‖X x-X y‖ := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (abs_norm_sub_norm_le _ _))
      rw [sub_self,abs_zero]; positivity
    by_cases hy : ‖X y‖ ≤ 1
    · refine ht.trans ?_
      simpa only [inv_mul_cancel_right] using h.increment hr hz hy
    by_cases hx : ‖X x‖ ≤ 1
    · refine ht.trans ?_
      rw [norm_sub_rev]
      simpa only [mul_inv_rev,inv_inv,inv_mul_cancel_right] using h.reverse_increment hr hz hx
    rw [min_eq_left (le_of_not_ge hx),min_eq_left (le_of_not_ge hy),sub_self,abs_zero]
    positivity
  rw [min_eq_left (le_of_not_ge hz),mul_one]
  refine le_trans ?_ (show 1 ≤ (C:ℝ) by exact_mod_cast MarkWave.conjugateCost_pos r s D)
  rw [abs_sub_le_iff]
  constructor
  · exact (sub_le_self _ (by positivity)).trans (min_le_left _ _)
  exact (sub_le_self _ (by positivity)).trans (min_le_left _ _)

theorem metric_lower (h : CoordinateLaws s D X) (hr : Fintype.card I ≤ r)
    (A : Gauge G) (ha : ∀ x, min 1 ‖X x‖ ≤ A.size x) (x : G) :
    min 1 ‖X x‖ ≤ (C:ℝ) * A.δ 1 x := by
  have hh := A.maximal (f := fun y => min 1 ‖X y‖) (Nat.cast_pos.mpr
    (MarkWave.conjugateCost_pos r s D)) (fun a b => by
      rw [Real.dist_eq]
      exact (h.clip hr _ _).trans (mul_le_mul_of_nonneg_left (ha _) (Nat.cast_nonneg _))) 1 x
  rwa [Real.dist_eq,h.zero,norm_zero,min_eq_right zero_le_one,zero_sub,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ min 1 ‖X x‖)] at hh

end SarnakK.PrimeTransfer.MarkWave.Lifting.CoordinateLaws
