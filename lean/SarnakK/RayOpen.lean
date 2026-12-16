module

public import SarnakK.PrincipalExtension

/-!
# Openness of the finite ray condition

On finite units the condition away from b holds automatically. Thus the
whole condition says that the finite part of (u - 1) / b is integral,
an open condition in the restricted product topology.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain

set_option backward.isDefEq.respectTransparency false in
theorem ray_open {K : Type} [Field K] [NumberField K] {b : ℕ} (hb : 0 < b) :
    IsOpen {u : finiteUnits K | ∀ v : HeightOneSpectrum (𝓞 K),
      (b : 𝓞 K) ∈ v.asIdeal → Valued.v (u.val.val.2 v - 1) ≤ v.intValuation (b : 𝓞 K)} := by
  have hbn : (b : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  let d := diagonalInteger (b : 𝓞 K) hbn
  let F (u : finiteUnits K) := ((u.val.val - 1) * d.inv).2
  have hproj : Continuous (fun x : AdeleRing (𝓞 K) K => x.2) := continuous_snd
  have hv : Continuous (fun a : IdeleGroup (𝓞 K) K => a.val) := Units.continuous_val
  have hval : Continuous (fun u : finiteUnits K => u.val.val) :=
    hv.comp continuous_subtype_val
  have hs : Continuous (fun u : finiteUnits K => (u.val.val - 1) * d.inv) :=
    (hval.sub continuous_const).mul continuous_const
  have hF : Continuous F := hproj.comp hs
  let U : Set (FiniteAdeleRing (𝓞 K) K) :=
    {x | ∀ v : HeightOneSpectrum (𝓞 K), x v ∈ v.adicCompletionIntegers K}
  have hU : IsOpen U :=
    RestrictedProduct.isOpen_forall_mem
      (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
      (fun _ => Valued.isOpen_valuationSubring _)
  have test (u : finiteUnits K) (v : HeightOneSpectrum (𝓞 K)) :
      F u v ∈ v.adicCompletionIntegers K ↔
      Valued.v (u.val.val.2 v - 1) ≤ v.intValuation (b : 𝓞 K) := by
    have hd : Valued.v (placeUnit v d : v.adicCompletion K) = v.intValuation (b : 𝓞 K) :=
      place_diagonalInteger v _ hbn
    have hp : 0 < v.intValuation (b : 𝓞 K) :=
      lt_of_le_of_ne zero_le (v.intValuation_ne_zero _ hbn).symm
    change Valued.v ((u.val.val.2 v - 1) *
      ((placeUnit v d)⁻¹ : (v.adicCompletion K)ˣ).val) ≤ 1 ↔ _
    rw [Units.val_inv_eq_inv_val, map_mul, map_inv₀, hd, ← div_eq_mul_inv,
      div_le_iff₀ hp, one_mul]
  suffices he : {u : finiteUnits K | ∀ v : HeightOneSpectrum (𝓞 K),
      (b : 𝓞 K) ∈ v.asIdeal → Valued.v (u.val.val.2 v - 1) ≤ v.intValuation (b : 𝓞 K)} =
      F ⁻¹' U by
    rw [he]
    exact hU.preimage hF
  apply Set.ext
  intro u
  constructor
  · intro h v
    apply (test u v).mpr
    by_cases hm : (b : 𝓞 K) ∈ v.asIdeal
    · exact h v hm
    rw [HeightOneSpectrum.intValuation_eq_one_iff.mpr hm]
    have hu : u.val.val.2 v ∈ v.adicCompletionIntegers K := (u.property v).le
    exact (v.adicCompletionIntegers K).sub_mem hu (v.adicCompletionIntegers K).one_mem
  · exact fun h v _ => (test u v).mp (h v)

end SarnakK.Hecke
