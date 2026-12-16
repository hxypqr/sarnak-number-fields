module

public import SarnakK.SignBridgeSigned
public import SarnakK.SignBridgeChoose

/-!
# Reading off the arithmetic quantities in a harmonic row

All conditional means and mixed terms are computed with actual prime
weights. The Gram test uses the common active set, which only needs
to contain the support of the test before subtracting its mark.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable {Ω P S T F : Finset (𝓞 K)} {A : 𝓞 K → ℂ}

def mean (P : Finset (𝓞 K)) (g : ↥P → Test) : Test :=
  ∑ p, bandWeights P p • g p

def mixed (P : Finset (𝓞 K)) (g : ↥P → Test) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else
    bandWeights P i * bandWeights P j * testCross (g i) (g j)

theorem InWindow.mean {P : Finset (𝓞 K)} {g : ↥P → Test} (h : ∀ i, InWindow Ω (g i)) :
    InWindow Ω (mean P g) := by
  constructor
  · intro n
    rw [Harmonic.mean,Finset.sum_apply,Complex.im_sum]
    exact Finset.sum_eq_zero fun p _ => by simp [(h p).real]
  · simp [Harmonic.mean,Finset.sum_apply,fun i => (h i).zero]
  · intro n hn
    simp [Harmonic.mean,Finset.sum_apply,fun i => (h i).outside n hn]

theorem band_mean (Ω : Finset (𝓞 K)) (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (g : ↥P → Test) :
    (band Ω P hne hp).mean (fun i => project Ω (g i)) = project Ω (mean P g) := by
  rw [mean,map_sum]
  simp only [DilationBand.mean,map_smul]
  rfl

theorem band_mixed (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    {g : ↥P → Test} (h : ∀ i, InWindow Ω (g i)) :
    (band Ω P hne hp).mixed (fun i => project Ω (g i)) = mixed P g := by
  simp only [DilationBand.mixed,mixed,fun j => (h j).pair]
  rfl

theorem Fits.mixed_push (h : Fits Ω P A) (hne : P.Nonempty)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) :
    (band Ω P hne hp).mixed (fun i => (band Ω P hne hp).push i (project Ω A)) =
      mixed P (fun i => primePush i.val A) := by
  simp_rw [h.push_apply]
  exact band_mixed hne hp (fun i => h.push i.property (prime_sign (hp _ i.property)).1)

theorem band_mark (h : InWindow Ω A) (P : Finset (𝓞 K)) :
    mark Ω P (project Ω A) = project Ω (orderedMass P 1 * A) := by
  rw [mark,h.recover]

def Controlled (Ω T P : Finset (𝓞 K)) (A : Test) (c : ℝ)
    (U : Fin 4 → Set (Space Ω)) : Prop :=
  ∃ t, WaveCost (U t) c (multiplier Ω T (project Ω (orderedMass P 1 * A - A)))

theorem Controlled.estimate {c ε : ℝ} {U : Fin 4 → Set (Space Ω)}
    (h : Controlled Ω T P A c U)
    (hs : F ⊆ S) (hw : S ⊆ Ω) (ha : ∀ n ∉ F, A n = 0) (hi : InWindow Ω A)
    (hg : ∀ t, ∀ x, WaveCost (U t) c x → |inner ℝ (vector Ω T F) x| ≤ ε) :
    |score (vector Ω T S) (multiplier Ω T) (project Ω A - mark Ω P (project Ω A))| ≤ ε := by
  obtain ⟨t,ht⟩ := h
  have ha' (n : 𝓞 K) (hn : n ∉ F) : (orderedMass P 1 * A - A) n = 0 := by
    simp [ha n hn]
  have h₁ := hg t _ ht
  change |score _ _ _| ≤ ε at h₁
  rw [score_eq T (hs.trans hw) ha'] at h₁
  rw [band_mark hi,← map_sub,← neg_sub, map_neg]
  simp only [score,map_neg,inner_neg_right,abs_neg]
  change |score _ _ _| ≤ ε
  rw [score_eq T hw (fun n hn => ha' n (mt (@hs n) hn))]
  exact h₁

end SarnakK.WeightedDescent.Harmonic
