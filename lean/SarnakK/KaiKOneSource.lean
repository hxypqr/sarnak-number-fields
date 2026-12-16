module

public import SarnakK.KaiKOneTower
public import SarnakK.TowerInternal
public import SarnakK.MixedKKaiOne
public import SarnakK.DetectKGraph
public import SarnakK.PlaneKLieInverseTheorem

/-!
# Conditional Chowla and Sarnak from one prime-weight estimate

The only prime-weight hypothesis is a Gowers bound on full boxes
in one basis for one prescribed scale of the Cramér model. No
translated, congruence-restricted or general convex test is assumed.
The entire local argument can be conducted in that basis.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField PrimeClasses PrimeTransfer MarkWave

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem both_of_cramer_saving {e : Coordinates K} (hi : CoordinateInverse)
    (hv : Kai.CramerSaving e) (hd : ∀ s : ℕ, CentralEstimate e (s^2))
    (hn : CompletedHecke K) : Theorem12 K ∧ Theorem11 K := by
  have hg := comparison_windows e (fun s => by simpa only [pow_two] using hd s)
  exact both_of_one_tower hi hv.quantitative hv.ball_log hd hn fun hK =>
    hg.nested hK (hn.equation hK).alternative (hn.conductor hK)

theorem both_of_one_box (hi : FilteredInverse)
    (hv : Kai.OneBox K)
    (hd : ∀ (e : Coordinates K) (s : ℕ), MalcevCentralEstimate e s)
    (hn : NonNormCompletedEquation K) (hz : DedekindEquation K) :
    Theorem12 K ∧ Theorem11 K := by
  obtain ⟨e,he⟩ := hv
  exact both_of_cramer_saving hi.coordinate he
    (fun s => (hd e (s^2)).adapted.intrinsic.metric.integral.central) (hn.with_zeta hz)

theorem chowla_sarnak_of_one_box (hi : FilteredInverse)
    (hv : Kai.OneBox K)
    (hd : ∀ (e : Coordinates K) (s : ℕ), MalcevCentralEstimate e s)
    (hn : NonNormCompletedEquation K) (hz : DedekindEquation K)
    (hzero : ZeroFreeGerms K) :
    (∀ e : Coordinates K, OrdinaryChowla e) ∧ (∀ e : Coordinates K, UniformSarnak e) := by
  have hk := (hypothesis_iff_zeroFree (hn.with_zeta hz) hz.trivial).mpr hzero
  obtain ⟨h₁,h₂⟩ := both_of_one_box hi hv hd hn hz
  exact ⟨h₁ hk,h₂ hk⟩

/-- The inverse and factorization inputs can both be stated independently
of the number field, using integer orbits on nilmanifolds. -/
theorem both_of_lie_one_box (hi : NilsequenceInverse)
    (hv : Kai.OneBox K)
    (hd : ∀ s : ℕ, Central.Estimate dK (s^2))
    (hn : NonNormCompletedEquation K) (hz : DedekindEquation K) :
    Theorem12 K ∧ Theorem11 K := by
  obtain ⟨e,he⟩ := hv
  exact both_of_cramer_saving hi.filtered.coordinate he
    (fun s => ((hd s).malcev e).adapted.intrinsic.metric.integral.central) (hn.with_zeta hz)

theorem chowla_sarnak_of_lie_one_box (hi : NilsequenceInverse)
    (hv : Kai.OneBox K)
    (hd : ∀ s : ℕ, Central.Estimate dK (s^2))
    (hn : NonNormCompletedEquation K) (hz : DedekindEquation K)
    (hzero : ZeroFreeGerms K) :
    (∀ e : Coordinates K, OrdinaryChowla e) ∧ (∀ e : Coordinates K, UniformSarnak e) := by
  have hk := (hypothesis_iff_zeroFree (hn.with_zeta hz) hz.trivial).mpr hzero
  obtain ⟨h₁,h₂⟩ := both_of_lie_one_box hi hv hd hn hz
  exact ⟨h₁ hk,h₂ hk⟩

end SarnakK.Hecke
