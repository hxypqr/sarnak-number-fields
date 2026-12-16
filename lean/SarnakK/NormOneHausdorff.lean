module

public import SarnakK.NormOne

/-!
# Discreteness of the units in the norm-one group

Forgetting the inverse embeds the norm-one group continuously and
injectively in mixed space. Every integral unit lands in the discrete
integer lattice. Thus bounded regions with compact closure meet only
finitely many units, and the angular quotient is Hausdorff.
-/

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField

variable (K : Type) [Field K] [NumberField K]

theorem normUnits_isDiscrete :
    IsDiscrete ((normUnits K).range : Set ↥(normOne K)) := by
  let F : ↥(normOne K) → mixedEmbedding.mixedSpace K := fun x => x.val.val
  have hc : Continuous F := Units.continuous_val.comp continuous_subtype_val
  have hi : Function.Injective F := fun _ _ h => Subtype.ext (Units.ext h)
  have hd : IsDiscrete (mixedEmbedding.integerLattice K : Set (mixedEmbedding.mixedSpace K)) := by
    letI : DiscreteTopology ↥(mixedEmbedding.integerLattice K : Set (mixedEmbedding.mixedSpace K)) :=
      inferInstanceAs (DiscreteTopology ↥(mixedEmbedding.integerLattice K))
    exact DiscreteTopology.isDiscrete
  refine (hd.preimage hc.continuousOn hi).mono ?_
  rintro _ ⟨e,rfl⟩
  exact ⟨e.val,rfl⟩

theorem normUnits_isClosed :
    IsClosed ((normUnits K).range : Set ↥(normOne K)) := by
  letI : DiscreteTopology (normUnits K).range := (normUnits_isDiscrete K).to_subtype
  exact Subgroup.isClosed_of_discreteTopology

instance angQuot_t2 : T2Space (AngQuot K) := by
  letI : IsClosed ((normUnits K).range : Set ↥(normOne K)) := normUnits_isClosed K
  unfold AngQuot
  infer_instance

variable {K}

theorem normUnits_finite {s : Set ↥(normOne K)} (hs : IsCompact s) :
    {u : (𝓞 K)ˣ | normUnits K u ∈ s}.Finite := by
  have hi : Function.Injective (normUnits K) := by
    intro a b h
    have he := congrArg (fun x : ↥(normOne K) => x.val.val) h
    exact Units.ext (IsFractionRing.injective (𝓞 K) K (mixedEmbedding_injective K he))
  have hf := (hs.inter_right (normUnits_isClosed K)).finite
    ((normUnits_isDiscrete K).mono Set.inter_subset_right)
  refine (Set.Finite.preimage hi.injOn hf).subset ?_
  exact fun u hu => ⟨hu,⟨u,rfl⟩⟩

end SarnakK.Hecke
