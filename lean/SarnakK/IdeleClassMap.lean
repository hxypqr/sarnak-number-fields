module

public import SarnakK.IdeleProduct
public import SarnakK.IdeleOpen
public import SarnakK.PrincipalClass
public import SarnakK.UnramifiedTwist

/-!
# From idèle classes to ideal classes

The product over the finite places kills principal idèles. Its kernel
contains an open neighbourhood of the identity. Local uniformizers have
positive divisor exponent one with the normalization used by primeValue.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain Topology

variable (K : Type) [Field K] [NumberField K]

theorem principal_in_ker :
    IdeleGroup.principalSubgroup (𝓞 K) K ≤ (ideleClassProd K).ker := by
  rintro _ ⟨x,rfl⟩
  change ideleClassProd K (IdeleGroup.unitEmbedding (𝓞 K) K x) = 1
  rw [ideleClassProd_apply]
  refine Eq.trans ?_ (principal_class_prod K x)
  apply finprod_congr
  intro v
  have h : (IdeleGroup.unitEmbedding (𝓞 K) K x).val.2 v =
      ((x : K) : v.adicCompletion K) := rfl
  rw [h, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

theorem ideleClassProd_open :
    IsOpen ((ideleClassProd K).ker : Set (IdeleGroup (𝓞 K) K)) := by
  apply (ideleClassProd K).ker.isOpen_of_mem_nhds (g := 1)
  have h1 : ∀ v : HeightOneSpectrum (𝓞 K),
      Valued.v ((1 : IdeleGroup (𝓞 K) K).val.2 v) = 1 := by
    intro v
    change Valued.v (1 : v.adicCompletion K) = 1
    rw [map_one]
  refine Filter.mem_of_superset ((idele_units_open K).mem_nhds h1) ?_
  intro a ha
  change ideleClassProd K a = 1
  rw [ideleClassProd_apply]
  apply finprod_eq_one_of_forall_eq_one
  intro v
  rw [ha v, WithZero.log_one, neg_zero, zpow_zero]

def idealClassMap : ClassMap K where
  toClass := QuotientGroup.lift _ (ideleClassProd K) (principal_in_ker K)
  open_ker := by
    rw [← (QuotientGroup.isQuotientMap_mk
      (IdeleGroup.principalSubgroup (𝓞 K) K)).isOpen_preimage]
    exact ideleClassProd_open K
  unit := by
    intro v u hu
    change ideleClassProd K (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) = 1
    rw [ideleClassProd_local, HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hu,
      WithZero.log_one, neg_zero, zpow_zero]
  uniformizer := by
    intro v u hu
    change ideleClassProd K (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) = primeClass K v
    rw [ideleClassProd_local, hu, WithZero.log_exp, neg_neg, zpow_one]

end SarnakK.Hecke
