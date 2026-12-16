module

public import SarnakK.NormOne

/-!
# Extending the torsion part of a unit character

A single archimedean coordinate gives a faithful embedding of the
roots of unity. Its phase is a continuous character on the norm-one
group. A power of this phase realizes any prescribed character on the
finite cyclic group of torsion units.
-/

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField NumberField.mixedEmbedding Metric

variable {K : Type} [Field K] [NumberField K]

theorem complex_coordinate (K : Type) [Field K] [NumberField K] :
    ∃ p : mixedSpace K →+* ℂ, Continuous p := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  obtain hw | hw := w.isReal_or_isComplex
  · let i : {v : InfinitePlace K // v.IsReal} := ⟨w,hw⟩
    let p : mixedSpace K →+* ℂ :=
      { toFun := fun x => (x.1 i : ℂ)
        map_zero' := Complex.ofReal_zero
        map_one' := Complex.ofReal_one
        map_add' := fun x y => Complex.ofReal_add (x.1 i) (y.1 i)
        map_mul' := fun x y => Complex.ofReal_mul (x.1 i) (y.1 i) }
    have h : Continuous (fun x : mixedSpace K => x.1 i) :=
      (continuous_apply i).comp continuous_fst
    exact ⟨p,Complex.continuous_ofReal.comp h⟩
  · let i : {v : InfinitePlace K // v.IsComplex} := ⟨w,hw⟩
    let p : mixedSpace K →+* ℂ :=
      { toFun := fun x => x.2 i
        map_zero' := rfl
        map_one' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl }
    have h : Continuous (fun x : mixedSpace K => x.2 i) :=
      (continuous_apply i).comp continuous_snd
    exact ⟨p,h⟩

set_option backward.isDefEq.respectTransparency false in
theorem coordinate_phase (p : mixedSpace K →+* ℂ) (hp : Continuous p) :
    ∃ χ : ↥(normOne K) →ₜ* Circle, ∀ x : ↥(normOne K),
      (χ x : ℂ) = p x.val.val / (‖p x.val.val‖ : ℂ) := by
  let z (x : ↥(normOne K)) := p x.val.val
  have hne (x : ↥(normOne K)) : z x ≠ 0 := (x.val.isUnit.map p).ne_zero
  have hv : Continuous (fun u : (mixedSpace K)ˣ => u.val) := Units.continuous_val
  have hz : Continuous z := hp.comp (hv.comp continuous_subtype_val)
  let f (x : ↥(normOne K)) := z x / (‖z x‖ : ℂ)
  have hf (x : ↥(normOne K)) : ‖f x‖ = 1 := by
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
    have hm : z (x * y) = z x * z y := map_mul p x.val.val y.val.val
    unfold f
    rw [hm,norm_mul,Complex.ofReal_mul,div_mul_div_comm]

theorem torsion_twist (ρ : (𝓞 K)ˣ →* Circle) :
    ∃ χ : ↥(normOne K) →ₜ* Circle,
      ∀ e : (𝓞 K)ˣ, e ∈ NumberField.Units.torsion K → χ (normUnits K e) = ρ e := by
  obtain ⟨p,hp⟩ := complex_coordinate K
  obtain ⟨χ,hχ⟩ := coordinate_phase p hp
  let φ := p.comp (mixedEmbedding K)
  obtain ⟨g,hg⟩ := exists_zpow_surjective ↥(NumberField.Units.torsion K)
  let a := g.val
  have ha : IsOfFinOrder a := g.property
  letI : NeZero (orderOf a) := ⟨(orderOf_pos_iff.mpr ha).ne'⟩
  have hroot : IsPrimitiveRoot (φ (a : K)) (orderOf a) :=
    (IsPrimitiveRoot.coe_coe_iff.mpr (IsPrimitiveRoot.orderOf a)).map_of_injective φ.injective
  have hphase : (χ (normUnits K a) : ℂ) = φ (a : K) := by
    rw [hχ]
    change φ (a : K) / (‖φ (a : K)‖ : ℂ) = φ (a : K)
    rw [(hroot.isOfFinOrder (NeZero.ne _)).norm_eq_one, Complex.ofReal_one, div_one]
  have hr : (ρ a : ℂ) ^ orderOf a = 1 := by
    rw [← Circle.coe_pow, ← map_pow, pow_orderOf_eq_one, map_one, Circle.coe_one]
  obtain ⟨n,_,hn⟩ := hroot.eq_pow_of_pow_eq_one hr
  have hgen : (χ ^ n) (normUnits K a) = ρ a := by
    apply Circle.ext
    rw [ContinuousMonoidHom.pow_apply, Circle.coe_pow, hphase, hn]
  refine ⟨χ ^ n,?_⟩
  intro e he
  obtain ⟨m,hm⟩ := hg ⟨e,he⟩
  have hm' : a ^ m = e := by
    have h : ((g ^ m : NumberField.Units.torsion K) : (𝓞 K)ˣ) = e :=
      congrArg Subtype.val hm
    rw [Subgroup.coe_zpow] at h
    exact h
  rw [← hm', map_zpow, map_zpow, hgen, map_zpow]

end SarnakK.Hecke
