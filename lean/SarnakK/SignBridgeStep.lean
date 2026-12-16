module

public import SarnakK.SignBridgeReadout

/-!
# Conditional row estimates sufficient for one subtraction

The quantities required of the row construction here are sums on
the ring. The two transfer identities and the off-diagonal adjoint
formula are conclusions. The first, common active set is used for
selection. Its enlargement for a single candidate can also contain
the smaller annulus needed to estimate the score after lowering.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

structure Layers (Ω P Q T F S : Finset (𝓞 K)) : Prop where
  left : P.Nonempty
  right : Q.Nonempty
  p : ∀ p ∈ P, Prime (Ideal.span {p})
  q : ∀ q ∈ Q, Prime (Ideal.span {q})
  t : ∀ t ∈ T, Prime (Ideal.span {t})
  injective : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P
  size : ∀ p ∈ P, ∀ q ∈ P, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p
  pq : Apart P Q
  pt : Apart P T
  qt : Apart Q T
  active : F ⊆ S
  window : S ⊆ Ω

def embedded (Ω : Finset (𝓞 K)) (C : Test → Prop) (x : Space Ω) : Prop :=
  ∃ A, C A ∧ x = project Ω A

structure Step (Ω P Q T F S : Finset (𝓞 K)) (A : Test) (next : Test → Prop)
    (long : ℝ → Prop) (ε c : ℝ) (U : Fin 4 → Set (Space Ω)) where
  g : ↥P → Test
  d : Test
  G : ℝ
  L : ℝ
  τ : ℝ
  accuracy : 0 < τ
  budget : 2 * L * τ ≤ ε
  base : Fits Ω P A
  means : ∀ i, InWindow Ω (g i)
  first : Fits Ω P d
  second : Fits Ω Q d
  diff : Fits Ω P (d - mean P g)
  initial : ∀ n ∉ F, A n = 0
  smaller : ∀ n ∉ S, lower P A n = 0
  same : ∀ n ∉ F, lower P d n = 0
  larger : ∀ n ∉ F, lower Q d n = 0
  remove : |testCross (lower P A) (top T * lower P A) - testEnergy (lower P A)| ≤ ε
  pullBound : ∀ i : ↥P, testEnergy (primePull i.val A) ≤ G
  meanBound : ∀ i, testEnergy (g i) ≤ G
  pairs : |mixed P g - mixed P (fun i => primePush i.val A)| + 2 / P.card * G ≤ ε
  condition : |testCross (averagePush P A) (mean P g) - testEnergy (mean P g)| ≤ ε
  size : Real.sqrt (testEnergy A) ≤ L
  meanSize : Real.sqrt (testEnergy d) + Real.sqrt (testEnergy (mean P g)) ≤ 2*L
  approximate : Real.sqrt (testEnergy (d - mean P g)) ≤ τ
  errorLabel : |testCross (d - mean P g) (orderedMass P 1 * (d - mean P g)) -
    testEnergy (d - mean P g)| ≤ τ^2
  label : |testCross d (orderedMass P 1 * d) - testEnergy d| ≤ ε
  longer : long (pairing Ω (top T) (lower Q d)).re
  closed : next (A - lower P d)
  original : Controlled Ω T P A c U
  lowerLeft : Controlled Ω T Q (lower P d) c U
  lowerRight : Controlled Ω T P (lower Q d) c U

variable {Ω P Q T F S : Finset (𝓞 K)} {A : 𝓞 K → ℂ}

theorem InWindow.length (h : InWindow Ω A) :
    ‖project Ω A‖ = Real.sqrt (testEnergy A) := by
  rw [← h.norm,Real.sqrt_sq (norm_nonneg _)]

set_option maxHeartbeats 2000000 in
theorem Step.toConditional {next : Test → Prop} {long : ℝ → Prop} {ε c : ℝ}
    {U : Fin 4 → Set (Space Ω)} (h : Step Ω P Q T F S A next long ε c U)
    (l : Layers Ω P Q T F S) (hε : 0 < ε)
    (hg : ∀ t, ∀ x, WaveCost (U t) c x → |inner ℝ (vector Ω T F) x| ≤ ε/2) :
    Nonempty (ConditionalRows (band Ω P l.left l.p) (band Ω Q l.right l.q)
      (mark Ω P) (mark Ω Q) (vector Ω T S) (multiplier Ω T)
      (project Ω A) (embedded Ω next) long ε) := by
  have hm := InWindow.mean h.means
  refine ⟨⟨⟨fun i => project Ω (h.g i),project Ω h.d,2 / P.card,h.G,h.L,h.τ,h.accuracy,
    h.budget,h.base.transfer l.left l.p l.t l.pt l.window
      (fun n hn => h.initial n (mt (@l.active n) hn)) h.smaller,
    h.first.crossing h.second l.left l.right l.p l.q l.t l.pq l.pt l.qt l.window
      (fun n hn => h.same n (mt (@l.active n) hn)) (fun n hn => h.larger n (mt (@l.active n) hn)),
    ?_,h.base.distinct l.left l.p l.injective,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    (h.original.estimate l.active l.window h.initial h.base.toInWindow hg).trans
      (half_lt_self hε).le,?_,?_⟩⟩
  · rw [band_lower,h.base.recover,h.base.lower_inWindow.norm_weighted,h.base.lower_inWindow.norm]
    exact h.remove
  · intro i
    exact primeWeight_card l.left l.p l.size i.val i.property
  · intro i
    rw [h.base.pull_apply,(h.base.pull i.property).norm]
    exact h.pullBound i
  · intro i
    rw [(h.means i).norm]
    exact h.meanBound i
  · rw [band_mixed _ _ h.means,h.base.mixed_push]
    exact h.pairs
  · rw [band_upper,band_mean,h.base.recover,hm.pair,hm.norm]
    exact h.condition
  · rw [h.base.length]
    exact h.size
  · rw [band_mean,h.first.length,hm.length]
    exact h.meanSize
  · rw [band_mean,← map_sub,h.diff.length]
    exact h.approximate
  · rw [band_mean,← map_sub,h.diff.energy,h.diff.norm]
    exact h.errorLabel
  · rw [h.first.energy,h.first.norm]
    exact h.label
  · rw [band_lower,h.second.recover,
      score_eq T l.window (fun n hn => h.larger n (mt (@l.active n) hn))]
    exact h.longer
  · rw [band_lower,h.first.recover,← map_sub]
    exact ⟨_,h.closed,rfl⟩
  · rw [band_lower,h.first.recover]
    exact h.lowerLeft.estimate l.active l.window h.same h.first.lower_inWindow hg
  · rw [band_lower,h.second.recover]
    exact h.lowerRight.estimate l.active l.window h.larger h.second.lower_inWindow hg

end SarnakK.WeightedDescent.Harmonic
