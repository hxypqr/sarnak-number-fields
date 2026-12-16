module

public import SarnakK.MarkWaveConjugate
public import SarnakK.HeckeBridgeModulus

/-!
# Uniform Lipschitz control for reduced paths on a box
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev ColourMatrix

variable {e : Coordinates K} {p : Presentation} {M : Realization p} {s r D h : ℕ}

open MarkWave

theorem inverse_size (hm : NilSize M s D) (hr : p.dim ≤ r) {R : ℝ} (hR : 1 ≤ R)
    {x : M.G} (hx : ‖M.law.coord x‖ ≤ R) :
    ‖M.law.coord (x⁻¹)‖ ≤ (lawCost r s D:ℝ)*R^s := by
  have ht := zero_le_one.trans hR
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [M.law.invLaw]
  have hi : Fintype.card (Fin p.dim) ≤ r+r := by rw [Fintype.card_fin]; omega
  exact polynomial_size (hm.inv i) hi hR hx

def orbitCost (r s D : ℕ) (R : ℝ) :=
  (D:ℝ)*((lawCost r s D:ℝ)*((lawCost r s D:ℝ)*R^s*R)^s)*R

theorem observable_lip (hm : NilSize M s D) (hr : p.dim ≤ r) {R : ℝ}
    (hR : 1 ≤ R) {F : Space p.dim → ℂ} (hF : p.chart.Observable p.L F)
    {x y : Space p.dim} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖F x-F y‖ ≤ (D:ℝ)*((lawCost r s D:ℝ)*((lawCost r s D:ℝ)*R^s*R)^s)*‖x-y‖ := by
  obtain ⟨a,rfl⟩ := M.law.coord.surjective x
  obtain ⟨b,rfl⟩ := M.law.coord.surjective y
  let V := (lawCost r s D:ℝ)*R^s*R
  have hl : 1 ≤ (lawCost r s D:ℝ) := by exact_mod_cast lawCost_pos r s D
  have hV : R ≤ V := le_mul_of_one_le_left (zero_le_one.trans hR)
    (one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ hR))
  have hp := zero_le_one.trans hR
  have hi := (inverse_size hm hr hR hy).trans (le_mul_of_one_le_right (by positivity) hR)
  have he := law_product_lip hm hr (hR.trans hV) (hx.trans hV) hi (hy.trans hV) hi le_rfl
    (by rw [sub_self,norm_zero]; positivity)
  rw [mul_inv_cancel,hm.identity,sub_zero] at he
  refine (hF.lip _ _).trans ((mul_le_mul_of_nonneg_right hm.lip (norm_nonneg _)).trans ?_)
  rw [hm.displacement,mul_assoc (D:ℝ)]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

theorem coefficients_lip (hm : NilSize M s D) (hr : p.dim ≤ r)
    {F : Space p.dim → ℂ} (hF : p.chart.Observable p.L F) (P : Terms e)
    (a b : Fin p.dim → P.index → ℝ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hh : 1 ≤ h) {x : 𝓞 K} (hx : x ∈ cube e h) :
    ‖F (P.vector a x)-F (P.vector b x)‖ ≤ orbitCost r s D (P.radius h) * ‖a-b‖ := by
  have hR := P.one_le_radius hh
  have hp := zero_le_one.trans hR
  have h₁ := (P.norm_vector a hh hx).trans (mul_le_of_le_one_right hp ha)
  have h₂ := (P.norm_vector b hh hx).trans (mul_le_of_le_one_right hp hb)
  refine (observable_lip hm hr hR hF h₁ h₂).trans ?_
  rw [P.vector_sub,orbitCost,mul_assoc _ (P.radius h)]
  exact mul_le_mul_of_nonneg_left (P.norm_vector _ hh hx) (by positivity)

end SarnakK.PrimeTransfer.MarkGraph
