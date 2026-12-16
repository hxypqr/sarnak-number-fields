module

public import SarnakK.MarkWavePolynomial

/-!
# Explicit linear growth under conjugation near the identity
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open Malcev Hecke
open scoped Classical BigOperators

variable {r s D : ℕ} {R : ℝ} {I : Type} [Fintype I]

theorem pair_norm {x y : I → ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖Sum.elim x y‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr
  rintro (i|i)
  · exact (norm_le_pi_norm x i).trans hx
  exact (norm_le_pi_norm y i).trans hy

theorem pair_diff {x y a b : I → ℝ} (hx : ‖x-a‖ ≤ R) (hy : ‖y-b‖ ≤ R) :
    ‖Sum.elim x y-Sum.elim a b‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr
  rintro (i|i)
  · exact (norm_le_pi_norm (x-a) i).trans hx
  exact (norm_le_pi_norm (y-b) i).trans hy

def lawCost (r s D : ℕ) := polyCost (r+r) s D

def conjugateCost (r s D : ℕ) := lawCost r s D * lawCost r s D ^ s * lawCost r s D

theorem lawCost_pos (r s D : ℕ) : 0 < lawCost r s D := polyCost_pos _ _ _

theorem conjugateCost_pos (r s D : ℕ) : 0 < conjugateCost r s D := by
  have := lawCost_pos r s D
  unfold conjugateCost
  positivity

theorem conjugate_tower {r s D : ℕ → ℕ} (hr : TowerBound r) (hs : TowerBound s)
    (hD : TowerBound D) : TowerBound (fun n => conjugateCost (r n) (s n) (D n)) := by
  have h := polyCost_tower (hr.add hr) hs hD
  exact (h.mul (variable_power h hs)).mul h

variable {p : Presentation} {M : Realization p} {x y a b : M.G}

theorem law_product (h : NilSize M s D) (hr : p.dim ≤ r)
    (hx : ‖M.law.coord x‖ ≤ 1) (hy : ‖M.law.coord y‖ ≤ 1) :
    ‖M.law.coord (x*y)‖ ≤ lawCost r s D := by
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro j
  rw [M.law.mulLaw]
  have hi : Fintype.card (Fin p.dim ⊕ Fin p.dim) ≤ r+r := by
    rw [Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_le_add hr hr
  simpa only [lawCost,one_pow,mul_one] using polynomial_size (h.mul j) hi le_rfl (pair_norm hx hy)

theorem law_inverse (h : NilSize M s D) (hr : p.dim ≤ r)
    (hx : ‖M.law.coord x‖ ≤ 1) : ‖M.law.coord (x⁻¹)‖ ≤ lawCost r s D := by
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro j
  rw [M.law.invLaw]
  have hi : Fintype.card (Fin p.dim) ≤ r+r := by rw [Fintype.card_fin]; omega
  simpa only [lawCost,one_pow,mul_one] using polynomial_size (h.inv j) hi le_rfl hx

theorem law_product_lip (h : NilSize M s D) (hr : p.dim ≤ r) (hR : 1 ≤ R)
    (hx : ‖M.law.coord x‖ ≤ R) (hy : ‖M.law.coord y‖ ≤ R)
    (ha : ‖M.law.coord a‖ ≤ R) (hb : ‖M.law.coord b‖ ≤ R)
    {δ : ℝ} (h₁ : ‖M.law.coord x-M.law.coord a‖ ≤ δ)
    (h₂ : ‖M.law.coord y-M.law.coord b‖ ≤ δ) :
    ‖M.law.coord (x*y)-M.law.coord (a*b)‖ ≤ lawCost r s D * R^s * δ := by
  have hd := (norm_nonneg _).trans h₁
  have hR' := zero_le_one.trans hR
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (lawCost r s D:ℝ) * R^s * δ)).mpr
  intro j
  rw [Pi.sub_apply,M.law.mulLaw,M.law.mulLaw]
  have hi : Fintype.card (Fin p.dim ⊕ Fin p.dim) ≤ r+r := by
    rw [Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_le_add hr hr
  exact (polynomial_lip (h.mul j) hi hR (pair_norm hx hy) (pair_norm ha hb)).trans
    (mul_le_mul_of_nonneg_left (pair_diff h₁ h₂) (by positivity))

theorem law_conjugation (h : NilSize M s D) (hr : p.dim ≤ r)
    (ha : ‖M.law.coord a‖ ≤ 1) (hx : ‖M.law.coord x‖ ≤ 1) :
    ‖M.law.coord (a*x*a⁻¹)‖ ≤ conjugateCost r s D * ‖M.law.coord x‖ := by
  have h₁ : 1 ≤ (lawCost r s D:ℝ) := by exact_mod_cast lawCost_pos r s D
  have hz : ‖M.law.coord 1‖ ≤ 1 := by rw [h.identity,norm_zero]; exact zero_le_one
  have he := law_product_lip h hr le_rfl ha hx ha hz (δ := ‖M.law.coord x‖)
    (by rw [sub_self,norm_zero]; positivity) (by rw [h.identity,sub_zero])
  rw [mul_one,one_pow,mul_one] at he
  have hi := law_inverse h hr ha
  have hh := law_product_lip h hr h₁ (law_product h hr ha hx) hi (ha.trans h₁) hi he
    (by rw [sub_self,norm_zero]; positivity)
  rw [mul_inv_cancel,h.identity,sub_zero,← mul_assoc] at hh
  simpa only [conjugateCost,Nat.cast_mul,Nat.cast_pow,mul_assoc] using hh

end SarnakK.PrimeTransfer.MarkWave
