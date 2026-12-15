module

public import SarnakK.Hecke

/-!
# The subgroup of idèles with unit components at every finite place

Simultaneous integrality is open in the restricted product topology.
Apply this to the finite components of the idèle and its inverse.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain

set_option backward.isDefEq.respectTransparency false in
theorem idele_units_open (K : Type) [Field K] [NumberField K] :
    IsOpen {a : IdeleGroup (𝓞 K) K | ∀ v : HeightOneSpectrum (𝓞 K),
      Valued.v (a.val.2 v) = 1} := by
  have hfin : IsOpen {x : FiniteAdeleRing (𝓞 K) K |
      ∀ v : HeightOneSpectrum (𝓞 K), x v ∈ v.adicCompletionIntegers K} :=
    RestrictedProduct.isOpen_forall_mem
      (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
      (fun _ => Valued.isOpen_valuationSubring _)
  have hproj : Continuous (fun x : AdeleRing (𝓞 K) K => x.2) := continuous_snd
  have hv : Continuous (fun a : IdeleGroup (𝓞 K) K => a.val) := Units.continuous_val
  have hi : Continuous (fun a : IdeleGroup (𝓞 K) K => a.inv) := Units.continuous_coe_inv
  have ho := (hfin.preimage (hproj.comp hv)).inter (hfin.preimage (hproj.comp hi))
  suffices he : {a : IdeleGroup (𝓞 K) K | ∀ v : HeightOneSpectrum (𝓞 K),
      Valued.v (a.val.2 v) = 1} =
      {a : IdeleGroup (𝓞 K) K | ∀ v : HeightOneSpectrum (𝓞 K),
        a.val.2 v ∈ v.adicCompletionIntegers K} ∩
      {a : IdeleGroup (𝓞 K) K | ∀ v : HeightOneSpectrum (𝓞 K),
        a.inv.2 v ∈ v.adicCompletionIntegers K} by
    rw [he]
    exact ho
  ext a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  let u (v : HeightOneSpectrum (𝓞 K)) : (v.adicCompletion K)ˣ :=
    ⟨a.val.2 v, a.inv.2 v,
      congrArg (fun x : AdeleRing (𝓞 K) K => x.2 v) a.val_inv,
      congrArg (fun x : AdeleRing (𝓞 K) K => x.2 v) a.inv_val⟩
  have h (v : HeightOneSpectrum (𝓞 K)) :
      Valued.v (a.val.2 v) = 1 ↔
        a.val.2 v ∈ v.adicCompletionIntegers K ∧ a.inv.2 v ∈ v.adicCompletionIntegers K :=
    (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
      (a := u v)).symm
  exact ⟨fun ha => ⟨fun v => ((h v).mp (ha v)).1, fun v => ((h v).mp (ha v)).2⟩,
    fun ha v => (h v).mpr ⟨ha.1 v, ha.2 v⟩⟩

end SarnakK.Hecke
