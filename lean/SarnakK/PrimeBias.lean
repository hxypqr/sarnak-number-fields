module

public import SarnakK.DyadicGain
public import SarnakK.PrimeExchanges

/-!
# Dyadic lowering with primes supplied by the Hecke estimates

The prime generators may be requested in any prescribed neighbourhood
of the identity. Intersect it with the fixed window before applying the
prime count, to keep all lowered supports on the smaller annulus.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Set Filter Topology SarnakK.ColourMatrix SarnakK.Frequency SarnakK.PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem hecke_dyadic_gain (H : Hypothesis K) (hc : NormAlternative K) :
    ∃ χ : AngMode K → HeckeCharacter K,
    ∃ D : ∀ (i : AngMode K) (ψ : ClassChar K), Regularized ((idealClassMap K).twist (χ i) ψ),
    χ 1 = 1 ∧
    (∀ i ψ, MatchesRay 1 (angularFamily 1 i) ((idealClassMap K).twist (χ i) ψ)) ∧
    ∀ {B T₀ C : ℝ}, 1 ≤ B → 1 ≤ T₀ → 0 ≤ C →
    (∀ i ψ, DiskGrowth (D i ψ) B (T₀ * (1 + (angHeight i : ℝ))) C) →
    ∀ U ∈ 𝓝 (1 : V), ∃ T : ℕ → Finset (𝓞 K), MitsuiLower T id atTop ∧
      (∀ n, ∀ y ∈ T n, (n : ℝ)⁻¹ • arch K y ∈ U) ∧
      (∀ n, Set.InjOn (fun y : 𝓞 K => Ideal.span ({y} : Set (𝓞 K))) ↑(T n)) ∧
      (∀ n, ∀ y ∈ T n, Prime (Ideal.span {y}) ∧
        (Ideal.absNorm (Ideal.span {y}) : ℝ) ∈ Icc (3/4 * (n : ℝ) ^ dK) (5/4 * (n : ℝ) ^ dK)) ∧
      DyadicGain T := by
  obtain ⟨χ,D,hχ,hray,h⟩ := prime_exchanges H hc (r := 3/4) (R := 5/4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨χ,D,hχ,hray,?_⟩
  intro B T₀ C hB hT₀ hC hg U hU
  obtain ⟨T,hT,hmem,hi,hp,_⟩ := h hB hT₀ hC hg (U ∩ dyadicWindow K)
    (inter_mem hU (dyadicWindow_mem_nhds K))
  exact ⟨T,hT,fun n y hy => (hmem n y hy).1,hi,hp,
    dyadic_gain T hT (fun n p hpn => (hmem n p hpn).2) hi hp⟩

end SarnakK.Hecke
