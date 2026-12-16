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
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField SarnakK.Frequency Topology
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

theorem normOne_closedEmbedding (K : Type) [Field K] [NumberField K] :
    IsClosedEmbedding (fun u : ↥(normOne K) => u.val.val) := by
  have hr : Set.range (fun u : ↥(normOne K) => u.val.val) =
      {x : mixedEmbedding.mixedSpace K | mixedEmbedding.norm x = 1} := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact u.property
    · intro h
      change mixedEmbedding.norm x = 1 at h
      exact ⟨⟨mixedUnit x (ne_of_eq_of_ne h one_ne_zero),h⟩, rfl⟩
  have he : IsEmbedding (Units.val : (mixedSpace K)ˣ → mixedSpace K) :=
    (Units.isOpenEmbedding_val (R := mixedSpace K)).isEmbedding
  refine ⟨he.comp IsEmbedding.subtypeVal, ?_⟩
  rw [hr]
  exact isClosed_eq (mixedEmbedding.continuous_norm K) continuous_const

set_option maxHeartbeats 1000000 in
theorem angular_representatives :
    ∃ A : Set ↥(normOne K), IsCompact A ∧ ∀ z : AngQuot K,
      ∃ u ∈ A, QuotientGroup.mk' (normUnits K).range u = z := by
  let A := (fun u : ↥(normOne K) => u.val.val) ⁻¹' closure (normLeOne K)
  have hb : Bornology.IsBounded (normLeOne K) := isBounded_normLeOne (K := K)
  have hc : IsCompact (closure (normLeOne K)) := Bornology.IsBounded.isCompact_closure (α := mixedSpace K) (s := normLeOne K) hb
  have ha : IsCompact A := (normOne_closedEmbedding K).isCompact_preimage hc
  refine ⟨A,ha,fun z => ?_⟩
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (normUnits K).range z
  have hn : mixedEmbedding.norm x.val.val = 1 := x.property
  obtain ⟨e,he⟩ := exists_unit_smul_mem (ne_of_eq_of_ne hn one_ne_zero)
  let u := normUnits K e * x
  have hu : mixedEmbedding.norm u.val.val = 1 := u.property
  have hcone : u.val.val ∈ fundamentalCone K := he
  have hq : QuotientGroup.mk' (normUnits K).range (normUnits K e) = 1 :=
    (QuotientGroup.eq_one_iff (N := (normUnits K).range) _).mpr ⟨e,rfl⟩
  refine ⟨u, subset_closure (mem_normLeOne.mpr ⟨hcone,hu.le⟩), ?_⟩
  rw [show u = normUnits K e * x from rfl, map_mul, hq]
  exact (one_mul (QuotientGroup.mk' (normUnits K).range x)).trans hx

instance angQuotCompact : CompactSpace (AngQuot K) := by
  obtain ⟨A,hA,hs⟩ := angular_representatives K
  let q := QuotientGroup.mk' (normUnits K).range
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hu : q '' A = Set.univ := Set.eq_univ_of_forall fun z => hs z
  exact ⟨by rw [← hu]; exact hA.image hq⟩

end SarnakK.Hecke
