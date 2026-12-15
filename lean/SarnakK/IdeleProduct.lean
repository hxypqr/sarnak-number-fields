module

public import SarnakK.IdealClass

/-!
# The class of the finite divisor of an idèle

At a uniformizer the multiplicative valuation is exp(-1), so the
exponent in the divisor is the negative of its logarithm. The idèle
condition makes the product finite before passing to the class group.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain

variable (K : Type) [Field K] [NumberField K]

private theorem class_finite (a : IdeleGroup (𝓞 K) K) :
    Function.HasFiniteMulSupport (fun v : HeightOneSpectrum (𝓞 K) =>
      primeClass K v ^ (-(WithZero.log (Valued.v (a.val.2 v)) : ℤ))) := by
  have h := (AdeleRing.isUnit_iff.mp a.isUnit).2.2
  rw [Filter.eventually_cofinite] at h
  refine h.subset ?_
  intro v hv he
  apply hv
  change primeClass K v ^ (-(WithZero.log (Valued.v (a.val.2 v)) : ℤ)) = 1
  rw [he, WithZero.log_one, neg_zero, zpow_zero]

set_option backward.isDefEq.respectTransparency false in
def ideleClassProd : IdeleGroup (𝓞 K) K →* ClassGroup (𝓞 K) where
  toFun a := ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    primeClass K v ^ (-(WithZero.log (Valued.v (a.val.2 v)) : ℤ))
  map_one' := by
    apply finprod_eq_one_of_forall_eq_one
    intro v
    change primeClass K v ^ (-(WithZero.log (Valued.v (1 : v.adicCompletion K)) : ℤ)) = 1
    rw [map_one, WithZero.log_one, neg_zero, zpow_zero]
  map_mul' a b := by
    rw [← finprod_mul_distrib (class_finite K a) (class_finite K b)]
    apply finprod_congr
    intro v
    have ha : Valued.v (a.val.2 v) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((AdeleRing.isUnit_iff.mp a.isUnit).2.1 v)
    have hb : Valued.v (b.val.2 v) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((AdeleRing.isUnit_iff.mp b.isUnit).2.1 v)
    have hmul : (a * b).val.2 v = a.val.2 v * b.val.2 v := rfl
    rw [hmul, map_mul, WithZero.log_mul ha hb, neg_add, zpow_add]

theorem ideleClassProd_apply (a : IdeleGroup (𝓞 K) K) :
    ideleClassProd K a = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      primeClass K v ^ (-(WithZero.log (Valued.v (a.val.2 v)) : ℤ)) := rfl

theorem ideleClassProd_local (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    ideleClassProd K (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) =
      primeClass K v ^ (-(WithZero.log (Valued.v (u : v.adicCompletion K)) : ℤ)) := by
  letI := Classical.decEq (HeightOneSpectrum (𝓞 K))
  have h (w : HeightOneSpectrum (𝓞 K)) :
      (IdeleGroup.ofAdicCompletion (𝓞 K) K v u).val.2 w =
        Pi.mulSingle (M := fun t : HeightOneSpectrum (𝓞 K) => t.adicCompletion K)
          v (u : v.adicCompletion K) w := rfl
  rw [ideleClassProd_apply, finprod_eq_single _ v]
  · rw [h, Pi.mulSingle_eq_same]
  · intro w hw
    rw [h, Pi.mulSingle_eq_of_ne hw, map_one, WithZero.log_one, neg_zero, zpow_zero]

end SarnakK.Hecke
