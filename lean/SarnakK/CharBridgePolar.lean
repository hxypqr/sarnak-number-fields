module

public import SarnakK.CharBridgeRayWave

/-! # Archimedean characters as angular and absolute-norm factors -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

def embedUnit (x : 𝓞 K) : Vˣ :=
  if hx : x = 0 then 1 else mixedUnit (arch K x) (arch_norm_ne hx)

theorem embedUnit_val {x : 𝓞 K} (hx : x ≠ 0) :
    (embedUnit x).val = arch K x := by rw [embedUnit,dite_eq_right hx,mixedUnit_val]

theorem embedUnit_mul {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) :
    embedUnit (x*y) = embedUnit x * embedUnit y := by
  apply Units.ext
  rw [embedUnit_val (mul_ne_zero hx hy),Units.val_mul,embedUnit_val hx,embedUnit_val hy,map_mul]

theorem unitNorm_pos (x : Vˣ) : 0 < mixedEmbedding.norm x.val :=
  lt_of_le_of_ne (mixedEmbedding.norm_nonneg x.val) (x.isUnit.map mixedEmbedding.norm).ne_zero.symm

def angularPart (γ : Vˣ →ₜ* Circle) : ↥(normOne K) →ₜ* Circle where
  toFun x := γ x.val
  map_one' := map_one γ
  map_mul' _ _ := map_mul γ _ _
  continuous_toFun := γ.continuous.comp continuous_subtype_val

theorem normOsc_circle (t : ℝ) {r : ℝ} (hr : 0 < r) :
    normOsc t r = (Circle.exp (Real.log r * t) : ℂ) := by
  rw [normOsc,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),Circle.coe_exp,
    Complex.ofReal_mul,Complex.ofReal_log hr.le,mul_assoc]

def polarChar (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) : Vˣ →ₜ* Circle where
  toFun x := σ (direction x.val) * Circle.exp (Real.log (mixedEmbedding.norm x.val) * t)
  map_one' := by
    have hd : direction (1:V) = 1 := direction_normOne (1:↥(normOne K))
    change σ (direction (1:V)) * Circle.exp (Real.log (mixedEmbedding.norm (1:V)) * t) = 1
    rw [hd,map_one,map_one,Real.log_one,zero_mul,Circle.exp_zero,one_mul]
  map_mul' x y := by
    simp only [Units.val_mul,direction_mul (unitNorm_pos x).ne' (unitNorm_pos y).ne',
      map_mul,Real.log_mul (unitNorm_pos x).ne' (unitNorm_pos y).ne',add_mul,Circle.exp_add]
    ac_rfl
  continuous_toFun := by
    have hd : Continuous (fun x : Vˣ => direction x.val) := by
      rw [continuous_iff_continuousAt]
      exact fun x => (direction_continuousAt (unitNorm_pos x).ne').comp
        Units.continuous_val.continuousAt
    have hl := ((mixedEmbedding.continuous_norm K).comp Units.continuous_val).log
      (fun x => (unitNorm_pos x).ne')
    exact (σ.continuous.comp hd).mul (Circle.exp.continuous.comp (hl.mul continuous_const))

theorem polarChar_eval (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) {x : 𝓞 K} (hx : x ≠ 0) :
    (polarChar σ t (embedUnit x):ℂ) = archPhase σ t x := by
  change ((σ (direction (embedUnit x).val) *
    Circle.exp (Real.log (mixedEmbedding.norm (embedUnit x).val) * t):Circle) : ℂ) = _
  have hr := unitNorm_pos (embedUnit x)
  rw [Circle.coe_mul,← normOsc_circle t hr,embedUnit_val hx,norm_arch,archPhase,ite_eq_right hx]

theorem polar_decomposition (γ : Vˣ →ₜ* Circle) :
    ∃ t : ℝ, γ = polarChar (angularPart γ) t := by
  obtain ⟨b,hb⟩ := ray_wave γ
  refine ⟨(dK:ℝ)⁻¹ * b,?_⟩
  apply DFunLike.ext
  intro x
  have hn := unitNorm_pos x
  have hu : (direction x.val).val * positiveRay K (Real.log (radius x.val)) = x := by
    apply Units.ext
    change (direction x.val).val.val * (Real.exp (Real.log (radius x.val)) • (1:V)) = x.val
    rw [direction_val hn.ne',Real.exp_log (radius_pos hn.ne'),mul_smul_comm,mul_one,
      smul_inv_smul₀ (radius_pos hn.ne').ne']
  change γ x = γ (direction x.val).val *
    Circle.exp (Real.log (mixedEmbedding.norm x.val) * ((dK:ℝ)⁻¹ * b))
  calc
    _ = γ ((direction x.val).val * positiveRay K (Real.log (radius x.val))) := congrArg γ hu.symm
    _ = _ := by
      rw [map_mul,hb,radius,Real.log_rpow hn]
      congr 2
      ring

end SarnakK.PrimeTransfer
