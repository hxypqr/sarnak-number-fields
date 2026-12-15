module

public import SarnakK.UnitTwist
public import SarnakK.LogSeparate

/-!
# Characters separate points of the angular quotient

Off the log lattice a dual basis coordinate detects the class. On the
lattice first divide out a unit. One place embeds the torsion units
faithfully. Either a power of its phase already separates the point,
or a torsion translate has phase one there. In the latter case a second
coordinate distinguishes this translate. Correct its torsion values
using the first place and its free unit values by logarithmic interpolation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField NumberField.mixedEmbedding NumberField.Units
open NumberField.Units.dirichletUnitTheorem
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private theorem log_div_zero (x y : ↥(normOne K))
    (h : logMap x.val.val = logMap y.val.val) : logMap (x / y).val.val = 0 := by
  have hn (z : ↥(normOne K)) : mixedEmbedding.norm z.val.val ≠ 0 :=
    ne_of_eq_of_ne (show mixedEmbedding.norm z.val.val = 1 from z.property) one_ne_zero
  have hm := logMap_mul (hn (x / y)) (hn y)
  change logMap (x / y * y).val.val = logMap (x / y).val.val + logMap y.val.val at hm
  rw [div_mul_cancel, h] at hm
  exact add_right_cancel (hm.symm.trans (zero_add _).symm)

private theorem phase_separate (x : ↥(normOne K)) (hz : logMap x.val.val = 0)
    (hx : x ≠ 1) : ∃ ψ : ↥(normOne K) →ₜ* Circle, ψ x ≠ 1 := by
  by_contra! hall
  have coord (p : mixedSpace K →+* ℂ) (hp : Continuous p)
      (hn : ‖p x.val.val‖ = 1) : p x.val.val = 1 := by
    obtain ⟨ψ,hψ⟩ := coordinate_phase p hp
    have h := hψ x
    rw [hall ψ, Circle.coe_one, hn, Complex.ofReal_one, div_one] at h
    exact h.symm
  apply hx
  apply Subtype.ext
  apply Units.ext
  change x.val.val = (1 : mixedSpace K)
  refine Prod.ext ?_ ?_
  · funext i
    let p : mixedSpace K →+* ℂ :=
      { toFun := fun z => (z.1 i : ℂ)
        map_zero' := Complex.ofReal_zero
        map_one' := Complex.ofReal_one
        map_add' := fun z w => Complex.ofReal_add (z.1 i) (w.1 i)
        map_mul' := fun z w => Complex.ofReal_mul (z.1 i) (w.1 i) }
    have hc : Continuous (fun z : mixedSpace K => z.1 i) :=
      (continuous_apply i).comp continuous_fst
    have hn := normAtPlace_of_log_zero x hz i.val
    rw [normAtPlace_apply_of_isReal i.property] at hn
    have h := coord p (Complex.continuous_ofReal.comp hc)
      ((Complex.norm_real (x.val.val.1 i)).trans hn)
    exact Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  · funext i
    let p : mixedSpace K →+* ℂ :=
      { toFun := fun z => z.2 i
        map_zero' := rfl
        map_one' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl }
    have hc : Continuous (fun z : mixedSpace K => z.2 i) :=
      (continuous_apply i).comp continuous_snd
    have hn := normAtPlace_of_log_zero x hz i.val
    rw [normAtPlace_apply_of_isComplex i.property] at hn
    exact coord p hc hn

theorem torsion_separate (x : ↥(normOne K)) (hz : logMap x.val.val = 0)
    (hx : x ∉ (normUnits K).range) :
    ∃ ψ : ↥(normOne K) →ₜ* Circle,
      (∀ e : (𝓞 K)ˣ, e ∈ torsion K → ψ (normUnits K e) = 1) ∧ ψ x ≠ 1 := by
  obtain ⟨p,hp⟩ := complex_coordinate K
  obtain ⟨α,hα⟩ := coordinate_phase p hp
  let φ := p.comp (mixedEmbedding K)
  obtain ⟨g,hg⟩ := exists_zpow_surjective ↥(torsion K)
  let a := g.val
  have ha : IsOfFinOrder a := g.property
  letI : NeZero (orderOf a) := ⟨(orderOf_pos_iff.mpr ha).ne'⟩
  have hprim : IsPrimitiveRoot (φ (a : K)) (orderOf a) :=
    (IsPrimitiveRoot.coe_coe_iff.mpr (IsPrimitiveRoot.orderOf a)).map_of_injective φ.injective
  have hroot : IsPrimitiveRoot (α (normUnits K a) : ℂ) (orderOf a) := by
    rw [hα]
    change IsPrimitiveRoot (φ (a : K) / (‖φ (a : K)‖ : ℂ)) (orderOf a)
    rw [(hprim.isOfFinOrder (NeZero.ne _)).norm_eq_one, Complex.ofReal_one, div_one]
    exact hprim
  have trivialOn (ψ : ↥(normOne K) →ₜ* Circle) (ha' : ψ (normUnits K a) = 1)
      (e : (𝓞 K)ˣ) (he : e ∈ torsion K) : ψ (normUnits K e) = 1 := by
    obtain ⟨m,hm⟩ := hg ⟨e,he⟩
    have h : ((g ^ m : torsion K) : (𝓞 K)ˣ) = e := congrArg Subtype.val hm
    rw [Subgroup.coe_zpow] at h
    change a ^ m = e at h
    rw [← h, map_zpow, map_zpow, ha', one_zpow]
  by_cases hpow : (α x : ℂ) ^ orderOf a = 1
  · obtain ⟨m,_,hm⟩ := hroot.eq_pow_of_pow_eq_one hpow
    let e := a ^ m
    have he : e ∈ torsion K := (torsion K).pow_mem g.property m
    have hm' : α (normUnits K e) = α x := by
      unfold e
      rw [map_pow, map_pow]
      apply Circle.ext
      rw [Circle.coe_pow, hm]
    let y := x / normUnits K e
    have hy : y ≠ 1 := fun h => hx ⟨e,(div_eq_one.mp h).symm⟩
    have hlog : logMap (normUnits K e).val.val = 0 := by
      change logMap (mixedEmbedding K (e : K)) = 0
      rw [logMap_eq_logEmbedding e]
      exact logEmbedding_eq_zero_iff.mpr he
    obtain ⟨β,hβ⟩ := phase_separate y (log_div_zero x (normUnits K e)
      (hz.trans hlog.symm)) hy
    have hr : (β (normUnits K a) : ℂ) ^ orderOf a = 1 := by
      rw [← Circle.coe_pow, ← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one,
        Circle.coe_one]
    obtain ⟨n,_,hn⟩ := hroot.eq_pow_of_pow_eq_one hr
    let ψ := β / (α ^ n)
    have hψ : ψ (normUnits K a) = 1 := by
      change β (normUnits K a) / (α ^ n) (normUnits K a) = 1
      apply div_eq_one.mpr
      apply Circle.ext
      rw [ContinuousMonoidHom.pow_apply, Circle.coe_pow, hn]
    refine ⟨ψ,trivialOn ψ hψ,?_⟩
    have hxy : ψ y = ψ x := by
      rw [show y = x / normUnits K e from rfl, map_div, trivialOn ψ hψ e he, div_one]
    have hy' : α y = 1 := by
      rw [show y = x / normUnits K e from rfl, map_div, hm', div_self']
    rw [← hxy]
    change β y / (α ^ n) y ≠ 1
    rwa [ContinuousMonoidHom.pow_apply, hy', one_pow, div_one]
  · refine ⟨α ^ orderOf a, trivialOn _ ?_, ?_⟩
    · rw [ContinuousMonoidHom.pow_apply, ← map_pow, ← map_pow, pow_orderOf_eq_one,
        map_one, map_one]
    · intro h
      rw [ContinuousMonoidHom.pow_apply] at h
      exact hpow (by rw [← Circle.coe_pow, h, Circle.coe_one])

theorem unit_separate (x : ↥(normOne K)) (hx : x ∉ (normUnits K).range) :
    ∃ ψ : ↥(normOne K) →ₜ* Circle, (∀ e, ψ (normUnits K e) = 1) ∧ ψ x ≠ 1 := by
  by_cases h : ∀ e : (𝓞 K)ˣ, logMap x.val.val ≠ logMap (normUnits K e).val.val
  · exact log_separate K x h
  push Not at h
  obtain ⟨e,he⟩ := h
  let y := x / normUnits K e
  have hy : y ∉ (normUnits K).range := by
    intro hm
    apply hx
    rw [← div_mul_cancel x (normUnits K e)]
    exact (normUnits K).range.mul_mem hm ⟨e,rfl⟩
  have hz : logMap y.val.val = 0 := log_div_zero x (normUnits K e) he
  obtain ⟨ψ,hψ,hne⟩ := torsion_separate y hz hy
  obtain ⟨L,hL⟩ := interpolate_units (ψ.toMonoidHom.comp (normUnits K)) hψ
  let γ := ψ / logTwist L
  have hγ (u) : γ (normUnits K u) = 1 := by
    change ψ (normUnits K u) / logTwist L (normUnits K u) = 1
    exact div_eq_one.mpr (hL u).symm
  refine ⟨γ,hγ,?_⟩
  have hxy : γ y = γ x := by
    rw [show y = x / normUnits K e from rfl, map_div, hγ, div_one]
  rw [← hxy]
  change ψ y / Circle.exp (L (logMap y.val.val)) ≠ 1
  rwa [hz, map_zero, Circle.exp_zero, div_one]

theorem ang_separate (K : Type) [Field K] [NumberField K] :
    ∀ x y : AngQuot K, x ≠ y → ∃ χ : AngQuot K →ₜ* Circle, χ x ≠ χ y := by
  intro x y hxy
  obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective (normUnits K).range (x / y)
  have hn : z ∉ (normUnits K).range := by
    intro hm
    have he : QuotientGroup.mk' (normUnits K).range z = 1 :=
      (QuotientGroup.eq_one_iff (N := (normUnits K).range) _).mpr hm
    exact hxy (div_eq_one.mp (hz.symm.trans he))
  obtain ⟨ψ,hu,hψ⟩ := unit_separate z hn
  have hk : (normUnits K).range ≤ ψ.toMonoidHom.ker := by
    rintro _ ⟨e,rfl⟩
    exact hu e
  let χ : AngQuot K →ₜ* Circle :=
    { toMonoidHom := QuotientGroup.lift _ ψ.toMonoidHom hk
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk (normUnits K).range).continuous_iff.mpr
          (map_continuous ψ) }
  refine ⟨χ,fun he => hψ ?_⟩
  change χ (QuotientGroup.mk' (normUnits K).range z) = 1
  rw [hz, map_div, he, div_self']

end SarnakK.Hecke
