module

public import SarnakK.ResidueRays

/-!
# Compactness of the norm-one quotient

The norm-one slice of the closure of the bounded part of the
fundamental cone is compact. Every orbit of the integral units meets
this slice, and its inclusion into the unit group is continuous.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField SarnakK.Frequency
open NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone

variable {K : Type} [Field K] [NumberField K]

theorem mixed_isUnit (x : mixedSpace K) (hx : mixedEmbedding.norm x ≠ 0) : IsUnit x := by
  refine Prod.isUnit_iff.mpr ⟨Pi.isUnit_iff.mpr ?_, Pi.isUnit_iff.mpr ?_⟩
  · intro w
    have h := mixedEmbedding.norm_ne_zero_iff.mp hx w.val
    rw [normAtPlace_apply_of_isReal w.property] at h
    exact isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp h)
  · intro w
    have h := mixedEmbedding.norm_ne_zero_iff.mp hx w.val
    rw [normAtPlace_apply_of_isComplex w.property] at h
    exact isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp h)

def mixedUnit (x : mixedSpace K) (hx : mixedEmbedding.norm x ≠ 0) : (mixedSpace K)ˣ :=
  (mixed_isUnit x hx).unit

@[simp] theorem mixedUnit_val (x : mixedSpace K) (hx : mixedEmbedding.norm x ≠ 0) :
    (mixedUnit x hx).val = x := rfl

variable (K)

def normOne : Subgroup (mixedSpace K)ˣ where
  carrier := {u | mixedEmbedding.norm u.val = 1}
  one_mem' := by
    change mixedEmbedding.norm (1 : mixedSpace K) = 1
    rw [map_one]
  mul_mem' := by
    intro u v hu hv
    change mixedEmbedding.norm u.val = 1 at hu
    change mixedEmbedding.norm v.val = 1 at hv
    change mixedEmbedding.norm (u.val * v.val) = 1
    rw [map_mul, hu, hv, one_mul]
  inv_mem' := by
    intro u hu
    change mixedEmbedding.norm u.val = 1 at hu
    have h := congrArg mixedEmbedding.norm u.val_inv
    rw [map_mul, map_one, hu, one_mul] at h
    exact h

instance normOneLocallyCompact : LocallyCompactSpace ↥(normOne K) := by
  have hc : IsClosed (normOne K : Set (mixedSpace K)ˣ) :=
    isClosed_eq ((mixedEmbedding.continuous_norm K).comp Units.continuous_val) continuous_const
  exact hc.locallyCompactSpace

def normUnits : (𝓞 K)ˣ →* ↥(normOne K) where
  toFun e := ⟨Units.map (arch K).toMonoidHom e, mixedEmbedding.norm_unit e⟩
  map_one' := Subtype.ext (map_one (Units.map (arch K).toMonoidHom))
  map_mul' e f := Subtype.ext (map_mul (Units.map (arch K).toMonoidHom) e f)

@[simp] theorem normUnits_val (e : (𝓞 K)ˣ) :
    (normUnits K e).val.val = arch K (e : 𝓞 K) := rfl

abbrev AngQuot := ↥(normOne K) ⧸ (normUnits K).range

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
instance angQuotCompact : CompactSpace (AngQuot K) := by
  let S := closure (normLeOne K) ∩ {x : mixedSpace K | mixedEmbedding.norm x = 1}
  have hc : IsCompact S := (isBounded_normLeOne K).isCompact_closure.inter_right
    (isClosed_eq (mixedEmbedding.continuous_norm K) continuous_const)
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp hc
  let L (x : S) : ↥(normOne K) :=
    ⟨mixedUnit x.val (ne_of_eq_of_ne x.property.2 one_ne_zero), x.property.2⟩
  have hL : Continuous L := by
    have he : Topology.IsEmbedding (Units.val : (mixedSpace K)ˣ → mixedSpace K) :=
      Units.isOpenEmbedding_val.isEmbedding
    have h : Continuous (fun x : S => (L x).val) :=
      he.continuous_iff.mpr continuous_subtype_val
    exact h.subtype_mk (fun x => (L x).property)
  let q := QuotientGroup.mk' (normUnits K).range
  have hq : Continuous q := QuotientGroup.continuous_mk
  refine Function.Surjective.compactSpace (hq.comp hL) ?_
  intro y
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (normUnits K).range y
  have hn : mixedEmbedding.norm x.val.val = 1 := x.property
  obtain ⟨e,he⟩ := exists_unit_smul_mem (ne_of_eq_of_ne hn one_ne_zero)
  let a := normUnits K e * x
  have ha : a.val.val ∈ S := by
    have h1 : mixedEmbedding.norm a.val.val = 1 := a.property
    have h2 : a.val.val ∈ fundamentalCone K := he
    exact ⟨subset_closure (mem_normLeOne.mpr ⟨h2,h1.le⟩),h1⟩
  have hrep : L ⟨a.val.val,ha⟩ = a := Subtype.ext (Units.ext rfl)
  have heq : q (normUnits K e) = 1 :=
    (QuotientGroup.eq_one_iff (N := (normUnits K).range) _).mpr ⟨e,rfl⟩
  refine ⟨⟨a.val.val,ha⟩,?_⟩
  rw [Function.comp_apply, hrep, show a = normUnits K e * x from rfl, map_mul, heq, one_mul]
  exact hx

end SarnakK.Hecke
