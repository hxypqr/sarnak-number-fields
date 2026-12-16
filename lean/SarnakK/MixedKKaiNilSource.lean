module

public import SarnakK.MixedKKaiNil
public import SarnakK.KaiKOneSource

/-!
# From the complete-box prime nilsequence estimate to both conclusions

The inverse principle is used once for the prime weight and once in the
window argument. The same Hecke hypothesis rules out real exceptional
zeros in the first use.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField PrimeClasses PrimeTransfer MarkWave

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem both_of_prime_nil {e : Coordinates K} (hi : NilsequenceInverse)
    (hv : Kai.PrimeNil e) (hd : ∀ s : ℕ, Central.Estimate dK (s^2))
    (hn : NonNormCompletedEquation K) (hz : DedekindEquation K) :
    Theorem12 K ∧ Theorem11 K := by
  have h (hk : Hypothesis K) := both_of_lie_one_box hi (hv.oneBox hk hi) hd hn hz
  exact ⟨fun hk => (h hk).1 hk,fun hk => (h hk).2 hk⟩

theorem chowla_sarnak_of_prime_nil {e : Coordinates K} (hi : NilsequenceInverse)
    (hv : Kai.PrimeNil e) (hd : ∀ s : ℕ, Central.Estimate dK (s^2))
    (hn : NonNormCompletedEquation K) (hz : DedekindEquation K)
    (hzero : ZeroFreeGerms K) :
    (∀ e : Coordinates K, OrdinaryChowla e) ∧ (∀ e : Coordinates K, UniformSarnak e) := by
  have hk := (hypothesis_iff_zeroFree (hn.with_zeta hz) hz.trivial).mpr hzero
  obtain ⟨h₁,h₂⟩ := both_of_prime_nil hi hv hd hn hz
  exact ⟨h₁ hk,h₂ hk⟩

end SarnakK.Hecke
