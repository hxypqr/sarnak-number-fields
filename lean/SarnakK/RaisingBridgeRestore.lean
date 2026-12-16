module

public import SarnakK.RaisingBridgeExperiment
public import SarnakK.RaisingBridgeMoments

/-!
# Restoring the harmonic moments from a finite experiment

The first two observations use single labels. The squared norm of the
conditional average uses pairs of distinct labels. The error budget z
covers the change from frozen to harmonic weights and, for the last
observation, the diagonal of the conditional averages.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {E : LiftExperiment ι κ ν} {g z e : ℝ}

private theorem restore_error {a b x y d : ℝ}
    (h : |a-x| + |b-y| ≤ z) (hd : |x-y| ≤ d) (he : z + d ≤ e) :
    |a-b| ≤ e := by
  have h₁ := abs_sub_le a x b
  have h₂ := abs_sub_le x y b
  rw [abs_sub_comm y b] at h₂
  linarith only [h₁,h₂,h,hd,he]

/-- Approximating each law separately is enough. -/
def SingleSample (E : LiftExperiment ι κ ν) (g z a b : ℝ) : Prop :=
  ∃ f : κ → ℝ, (∀ x, |f x| ≤ g) ∧
    |a - E.actualMean f| + |b - E.auxMean f| ≤ z

def PairSample (E : LiftExperiment ι κ ν) (g z a b : ℝ) : Prop :=
  ∃ f : ι → ℝ, (∀ i, |f i| ≤ g * E.overlap i) ∧
    |a - ∑ i, E.pairs i * f i| + |b - ∑ i, E.auxPairs i * f i| ≤ z

theorem SingleSample.estimate {a b : ℝ} (h : SingleSample E g z a b)
    (hg : 0 ≤ g) (he : z + g * E.singleLoss ≤ e) : |a-b| ≤ e := by
  obtain ⟨f,hf,h⟩ := h
  exact restore_error h (E.single_test hg hf) he

theorem PairSample.estimate {a b : ℝ} (h : PairSample E g z a b) (hl : PairBounds E)
    (hg : 0 ≤ g) (he : z + g * E.pairLoss ≤ e) : |a-b| ≤ e := by
  obtain ⟨f,hf,h⟩ := h
  exact restore_error h (E.pair_test hl hg hf) he

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

omit [NumberField K] in
private theorem finite_in_window {X : Test} {S : Finset (𝓞 K)} (h : ∀ x ∉ S, X x = 0) :
    (Function.support X).Finite := by
  apply S.finite_toSet.subset
  exact fun x hx => Classical.byContradiction fun h' => hx (h x h')

/-- T is the lower window, S the window of the input, and U the
upper window. All are finite. The upper approximation is only required
in harmonic mean square. The rounding is uniform on the input. -/
theorem lift_of_experiment {P T S U : Finset (𝓞 K)} {A D C C₀ : Test}
    {M r H G : ℝ}
    (hT : harmonicMoment T (fun _ => 1) ≤ M ^ 2)
    (hS : harmonicMoment S (fun _ => 1) ≤ M ^ 2)
    (hU : harmonicMoment U (fun _ => 1) ≤ M ^ 2)
    (hpre : ∀ p ∈ P, ∀ x ∉ T, p * x ∉ S)
    (ha : ∀ x ∉ S, A x = 0) (hd : ∀ x ∉ S, D x = 0)
    (hc : ∀ x ∉ U, C x = 0) (hc₀ : ∀ x ∉ U, C₀ x = 0)
    (hround : ∀ x, ‖D x - A x‖ ≤ r) (hr : (r * M)^2 ≤ e ^ 2)
    (hD : ∀ x, ‖D x‖ ≤ H) (hC : ∀ x, ‖C x‖ ≤ H) (hG : (H * M)^2 ≤ G ^ 2)
    (hsm : harmonicMoment U (C - C₀) ≤ e ^ 2)
    (hl : PairBounds E) (hg : 0 ≤ g)
    (hs : z + g * E.singleLoss ≤ e) (hp : z + g * E.pairLoss ≤ e)
    (hfirst : SingleSample E g z (testCross (averagePush P D) C) (testCross C₀ C))
    (hmark : SingleSample E g z (testCross C (orderedMass P 1 * C)) (testEnergy C))
    (hpair : PairSample E g z (offDiagonalEnergy P D) (testEnergy C₀)) :
    Nonempty (RoundedLift P A C e G) := by
  have hdiff (x : 𝓞 K) (hx : x ∉ S) : (D - A) x = 0 := by
    rw [Pi.sub_apply,hd x hx,ha x hx,sub_zero]
  have hbd (x : 𝓞 K) : ‖(D - A) x‖ ≤ r := hround x
  have hm := (abs_le.mp (hmark.estimate hg hs)).2
  refine ⟨{
    D := D
    C₀ := C₀
    rounded := finite_in_window hd
    auxiliary := finite_in_window hc₀
    finite := finite_in_window hc
    output := (testEnergy_window hc hC hU).trans hG
    pulls := fun p h => (pull_energy_window (P := P)
      (fun q hq x hx => hd _ (hpre q hq x hx)) hD hT p h).trans hG
    rounding := (testEnergy_window hdiff hbd hS).trans hr
    roundedPulls := fun p h => (pull_energy_window (P := P)
      (fun q hq x hx => hdiff _ (hpre q hq x hx)) hbd hT p h).trans hr
    smoothing := ?_
    pairs := by rw [abs_sub_comm]; exact hpair.estimate hl hg hp
    first := hfirst.estimate hg hs
    marked := by linarith only [hm]
  }⟩
  rw [energy_on_support _ U (fun x hx => by
    rw [Pi.sub_apply,hc x hx,hc₀ x hx,sub_zero])]
  exact hsm

end SarnakK.PrimeTransfer
