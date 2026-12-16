module

public import SarnakK.UntwistedMain
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# Mixed-space volume and norm-one translations

The determinant factor is fixed by the volume of a product of balls
whose radii are the local absolute values of the multiplier.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField MeasureTheory Set NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone NumberField.Units
open scoped Classical ENNReal NNReal Pointwise

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

omit [NumberField K] in
private theorem mass_mem_ball (x : V) (f : InfinitePlace K → ℝ≥0) :
    x ∈ convexBodyLT K f ↔ ∀ w, normAtPlace w x < f w := by
  constructor
  · rintro ⟨hr,hc⟩ w
    by_cases hw : w.IsReal
    · rw [normAtPlace_apply_of_isReal hw]
      exact mem_ball_zero_iff.mp (hr ⟨w,hw⟩ trivial)
    · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
      rw [normAtPlace_apply_of_isComplex hw']
      exact mem_ball_zero_iff.mp (hc ⟨w,hw'⟩ trivial)
  · intro h
    refine ⟨fun w _ => mem_ball_zero_iff.mpr ?_,fun w _ => mem_ball_zero_iff.mpr ?_⟩
    · rw [← normAtPlace_apply_of_isReal w.prop]
      exact h w
    · rw [← normAtPlace_apply_of_isComplex w.prop]
      exact h w

theorem normOne_mul_volume (a : ↥(normOne K)) (s : Set V) :
    volume ((fun x => a.val.val * x) '' s) = volume s := by
  let L := LinearMap.mulLeft ℝ a.val.val
  let f : InfinitePlace K → ℝ≥0 := fun w => ⟨normAtPlace w a.val.val,normAtPlace_nonneg _ _⟩
  have hn : mixedEmbedding.norm a.val.val = 1 := a.prop
  have hp (w : InfinitePlace K) : 0 < normAtPlace w a.val.val :=
    (normAtPlace_nonneg _ _).lt_of_ne
      (mixedEmbedding.norm_ne_zero_iff.mp (ne_of_eq_of_ne hn one_ne_zero) w).symm
  have hL : L '' convexBodyLT K 1 = convexBodyLT K f := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [mass_mem_ball] at hy ⊢
      intro w
      change normAtPlace w (a.val.val * y) < normAtPlace w a.val.val
      rw [map_mul]
      exact mul_lt_of_lt_one_right (hp w) (hy w)
    · intro hx
      let y := (a⁻¹).val.val * x
      have hey : a.val.val * y = x := by
        unfold y
        rw [← mul_assoc,show a.val.val * (a⁻¹).val.val = 1 from a.val.val_inv,one_mul]
      refine ⟨y,?_,hey⟩
      rw [mass_mem_ball] at hx ⊢
      intro w
      have h : normAtPlace w x < normAtPlace w a.val.val := hx w
      rw [← hey,map_mul] at h
      exact (mul_lt_mul_iff_right₀ (hp w)).mp (h.trans_eq (mul_one _).symm)
  have hprod : ∏ w, f w ^ w.mult = 1 := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_prod,NNReal.coe_pow,NNReal.coe_one]
    exact hn
  have h := Measure.addHaar_image_linearMap volume L (convexBodyLT K 1)
  rw [hL,convexBodyLT_volume,convexBodyLT_volume,hprod] at h
  simp only [Pi.one_apply,one_pow,Finset.prod_const_one,ENNReal.coe_one,mul_one] at h
  have hd : ENNReal.ofReal |LinearMap.det L| = 1 :=
    (ENNReal.mul_left_inj (ENNReal.coe_ne_zero.mpr (convexBodyLTFactor_ne_zero K))
      ENNReal.coe_ne_top).mp (h.symm.trans (one_mul _).symm)
  change volume (L '' s) = _
  rw [Measure.addHaar_image_linearMap,hd,one_mul]

theorem normOne_mul_preserving (a : ↥(normOne K)) :
    MeasurePreserving (fun x : V => a.val.val * x) := by
  have hm : Measurable (fun x : V => a.val.val * x) := measurable_const.mul measurable_id
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs,← normOne_mul_volume a ((fun x => a.val.val * x) ⁻¹' s)]
  exact congrArg volume (image_preimage_eq _ (fun x =>
    ⟨(a⁻¹).val.val * x,by
      rw [← mul_assoc,show a.val.val * (a⁻¹).val.val = 1 from a.val.val_inv,one_mul]⟩))

theorem unit_smul_preserving (e : (𝓞 K)ˣ) :
    MeasurePreserving (fun x : V => e • x) := normOne_mul_preserving (normUnits K e)

end SarnakK.Hecke

