module

public import SarnakK.CharBridgeCoordinate

/-! # Separation by the characters of the Archimedean torus -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

namespace ArchPeriod
variable (R : ArchPeriod K)

theorem project_phase {x : Vˣ} (hx : ∀ χ : R.Torus →ₜ* Circle, χ (R.project x) = 1)
    (p : V →+* ℂ) (hp : Continuous p)
    (h : ∀ z, p (R.cell z).val = (‖p (R.cell z).val‖:ℂ)) :
    p x.val = (‖p x.val‖:ℂ) := by
  obtain ⟨ψ,hψ⟩ := unit_phase p hp
  have hn (y : Vˣ) : (‖p y.val‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (y.isUnit.map p).ne_zero)
  have ht (z : InfinitePlace K → ℤ) : ψ (R.cell z) = 1 := by
    apply Circle.ext
    rw [hψ,Circle.coe_one]
    exact (div_eq_one_iff_eq (hn _)).mpr (h z)
  have he := hψ x
  rw [R.project_trivial hx _ ht,Circle.coe_one] at he
  exact (div_eq_one_iff_eq (hn _)).mp he.symm

theorem project_kernel {x : Vˣ} (hx : ∀ χ : R.Torus →ₜ* Circle, χ (R.project x) = 1) :
    x ∈ R.periods := by
  choose z hz using R.integer_placeLog hx
  refine ⟨z,Units.ext ?_⟩
  refine Prod.ext ?_ ?_
  · funext i
    let p : V →+* ℂ :=
      { toFun := fun y => (y.1 i : ℂ)
        map_zero' := Complex.ofReal_zero
        map_one' := Complex.ofReal_one
        map_add' := fun y w => Complex.ofReal_add (y.1 i) (w.1 i)
        map_mul' := fun y w => Complex.ofReal_mul (y.1 i) (w.1 i) }
    have hc : Continuous p := Complex.continuous_ofReal.comp
      ((continuous_apply i).comp continuous_fst)
    have h (w : InfinitePlace K → ℤ) : p (R.cell w).val = (‖p (R.cell w).val‖:ℂ) := by
      change (Real.exp ((w i.val:ℝ)*R.step):ℂ) = (‖(Real.exp ((w i.val:ℝ)*R.step):ℂ)‖:ℂ)
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have ht := R.project_phase hx p hc h
    change (x.val.1 i : ℂ) = (‖(x.val.1 i : ℂ)‖:ℂ) at ht
    rw [Complex.norm_real] at ht
    have he := hz i.val
    rw [normAtPlace_apply_of_isReal i.property] at he
    exact he.symm.trans (Complex.ofReal_injective ht).symm
  · funext i
    let p : V →+* ℂ :=
      { toFun := fun y => y.2 i
        map_zero' := rfl
        map_one' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl }
    have hc : Continuous p := (continuous_apply i).comp continuous_snd
    have h (w : InfinitePlace K → ℤ) : p (R.cell w).val = (‖p (R.cell w).val‖:ℂ) := by
      change (Real.exp ((w i.val:ℝ)*R.step):ℂ) = (‖(Real.exp ((w i.val:ℝ)*R.step):ℂ)‖:ℂ)
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have ht := R.project_phase hx p hc h
    have he := hz i.val
    rw [normAtPlace_apply_of_isComplex i.property] at he
    exact (congrArg Complex.ofReal he.symm).trans ht.symm

theorem separates (x y : R.Torus) (hxy : x ≠ y) : ∃ χ : R.Torus →ₜ* Circle, χ x ≠ χ y := by
  by_contra! h
  obtain ⟨u,_,hu⟩ := R.representatives (x/y)
  have hm := R.project_kernel (x:=u) fun χ => by rw [hu,map_div,h χ,div_self']
  have he : R.project u = 1 := (QuotientGroup.eq_one_iff (N:=R.periods) _).mpr hm
  exact hxy (div_eq_one.mp (hu.symm.trans he))

end ArchPeriod
end SarnakK.PrimeTransfer
