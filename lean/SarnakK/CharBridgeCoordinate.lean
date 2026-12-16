module

public import SarnakK.CharBridgeTorus

/-! # Logarithm and coordinate characters on the Archimedean torus -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

omit [NumberField K] in
theorem unit_phase (p : mixedSpace K →+* ℂ) (hp : Continuous p) :
    ∃ χ : Vˣ →ₜ* Circle, ∀ x : Vˣ,
      (χ x : ℂ) = p x.val / (‖p x.val‖ : ℂ) := by
  let z (x : Vˣ) := p x.val
  have hne (x : Vˣ) : z x ≠ 0 := (x.isUnit.map p).ne_zero
  have hv : Continuous (fun u : (mixedSpace K)ˣ => u.val) := Units.continuous_val
  have hz : Continuous z := hp.comp hv
  let f (x : Vˣ) := z x / (‖z x‖ : ℂ)
  have hf (x : Vˣ) : ‖f x‖ = 1 := by
    unfold f
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr (hne x))
  have hc : Continuous f := hz.div (Complex.continuous_ofReal.comp hz.norm)
    (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne x)))
  refine ⟨{ toFun := fun x => ⟨f x,mem_sphere_zero_iff_norm.mpr (hf x)⟩
            map_one' := ?_
            map_mul' := ?_
            continuous_toFun := hc.subtype_mk _ }, fun _ => rfl⟩
  · apply Circle.ext
    change p 1 / (‖p 1‖ : ℂ) = 1
    rw [map_one,norm_one,Complex.ofReal_one,div_one]
  · intro x y
    apply Circle.ext
    change f (x * y) = f x * f y
    have hm : z (x * y) = z x * z y := map_mul p x.val y.val
    unfold f
    rw [hm,norm_mul,Complex.ofReal_mul,div_mul_div_comm]

namespace ArchPeriod
variable (R : ArchPeriod K)

def placeLog (v : InfinitePlace K) : Vˣ →ₜ* Circle where
  toFun x := Circle.exp (2 * Real.pi * (Real.log (normAtPlace v x.val) / R.step))
  map_one' := by
    change Circle.exp (2 * Real.pi * (Real.log (normAtPlace v (1:V)) / R.step)) = 1
    simp
  map_mul' x y := by
    simp only [Units.val_mul,map_mul,Real.log_mul (unitPlace_pos x v).ne'
      (unitPlace_pos y v).ne',add_div,mul_add,Circle.exp_add]
  continuous_toFun := by
    have hc : Continuous (fun x : Vˣ => Real.log (normAtPlace v x.val)) :=
      ((continuous_normAtPlace v).comp Units.continuous_val).log
        fun x => (unitPlace_pos x v).ne'
    exact Circle.exp.continuous.comp (continuous_const.mul (hc.div_const _))

theorem project_trivial {x : Vˣ} (hx : ∀ χ : R.Torus →ₜ* Circle, χ (R.project x) = 1)
    (ψ : Vˣ →ₜ* Circle) (hψ : ∀ z, ψ (R.cell z) = 1) : ψ x = 1 := by
  have hk : R.periods ≤ ψ.toMonoidHom.ker := by
    rintro _ ⟨z,rfl⟩
    exact hψ z
  let χ : R.Torus →ₜ* Circle :=
    { toMonoidHom := QuotientGroup.lift _ ψ.toMonoidHom hk
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk R.periods).continuous_iff.mpr (map_continuous ψ) }
  exact hx χ

theorem integer_placeLog {x : Vˣ} (hx : ∀ χ : R.Torus →ₜ* Circle, χ (R.project x) = 1)
    (v : InfinitePlace K) : ∃ n : ℤ, normAtPlace v x.val = Real.exp ((n:ℝ) * R.step) := by
  have he (z : InfinitePlace K → ℤ) : R.placeLog v (R.cell z) = 1 := by
    change Circle.exp (2 * Real.pi * (Real.log (normAtPlace v (R.cell z).val) / R.step)) = 1
    rw [R.cell_norm,Real.log_exp,mul_div_cancel_right₀ _ R.pos.ne']
    exact Circle.exp_two_pi_mul_int _
  have h := R.project_trivial hx _ he
  change Circle.exp (2 * Real.pi * (Real.log (normAtPlace v x.val) / R.step)) = 1 at h
  obtain ⟨n,hn⟩ := Circle.exp_eq_one.mp h
  rw [mul_comm (n:ℝ)] at hn
  have hi := mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity) hn
  refine ⟨n,?_⟩
  rw [← (div_eq_iff R.pos.ne').mp hi,Real.exp_log (unitPlace_pos _ _)]

end ArchPeriod
end SarnakK.PrimeTransfer
