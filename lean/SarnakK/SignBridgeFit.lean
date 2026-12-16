module

public import SarnakK.SignBridgeConstant

/-!
# A rounded lift supplies the energy estimates for sign descent

The existing lifting estimate compares the test with its rounded
version and controls both the unmarked energy and the first moment.
An absolute error for the label is retained from the single-row
sample. All further smoothing errors in the descent are then zero.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

structure Action (Ω P Q T F S : Finset (𝓞 K)) (A C : Test) (next : Test → Prop)
    (long : ℝ → Prop) (ε c : ℝ) (U : Fin 4 → Set (Space Ω)) : Prop where
  base : Fits Ω P A
  first : Fits Ω P C
  second : Fits Ω Q C
  initial : ∀ n ∉ F, A n = 0
  smaller : ∀ n ∉ S, lower P A n = 0
  same : ∀ n ∉ F, lower P C n = 0
  larger : ∀ n ∉ F, lower Q C n = 0
  remove : |testCross (lower P A) (top T * lower P A) - testEnergy (lower P A)| ≤ ε
  longer : long (pairing Ω (top T) (lower Q C)).re
  closed : next (A - lower P C)
  original : Controlled Ω T P A c U
  lowerLeft : Controlled Ω T Q (lower P C) c U
  lowerRight : Controlled Ω T P (lower Q C) c U

variable {Ω P Q T F S : Finset (𝓞 K)} {A C : 𝓞 K → ℂ} {next : (𝓞 K → ℂ) → Prop}
    {long : ℝ → Prop} {e G ε c : ℝ} {U : Fin 4 → Set (Space Ω)}

set_option maxHeartbeats 1500000 in
theorem Action.step (h : Action Ω P Q T F S A C next long ε c U)
    (l : Layers Ω P Q T F S) (L : RoundedLift P A C e G)
    (hε : 0 < ε) (he : 0 ≤ e) (he' : e ≤ 1) (hG : 0 ≤ G)
    (hsmall : 4 * e * G + 6 * e ≤ ε) (hcard : 2 * G^2 ≤ e * P.card)
    (ha : testEnergy A ≤ G^2) (hp : ∀ i : ↥P, testEnergy (primePull i.val A) ≤ G^2)
    (hm : |testCross C (orderedMass P 1 * C) - testEnergy C| ≤ e) :
    Nonempty (Step Ω P Q T F S A next long ε c U) := by
  have hcost : 2 / (P.card : ℝ) * G^2 ≤ e := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr l.left) : (0:ℝ) < P.card)).mpr hcard
  have henergy := L.energy_error l.left l.p l.injective l.size h.base.finite he hG hcard
  have hpairs := l.constant_mixed h.base h.first.toInWindow hp L.output henergy
  have hmean := mean_const l.left l.p C
  have hs : Real.sqrt (testEnergy C) ≤ G := (Real.sqrt_le_iff.mpr ⟨hG,L.output⟩)
  have ht : 0 < 2 * (G + 1) := by positivity
  refine ⟨⟨fun _ => C,C,G^2,G+1,ε / (2*(G+1)),div_pos hε ht,?_,h.base,
    fun _ => h.first.toInWindow,h.first,h.second,?_,h.initial,h.smaller,h.same,h.larger,h.remove,
    hp,fun _ => L.output,?_,?_,?_,?_,?_,?_,?_,h.longer,h.closed,h.original,h.lowerLeft,h.lowerRight⟩⟩
  · rw [mul_div_cancel₀ _ ht.ne']
  · rw [hmean,sub_self]
    exact fits_zero _ _
  · linarith only [hpairs,hcost,hsmall,mul_le_mul_of_nonneg_left he' he]
  · rw [hmean]
    exact (L.first_error l.left l.p h.base.finite he he' hG).trans
      (by linarith only [he,mul_nonneg he hG,hsmall])
  · exact (Real.sqrt_le_iff.mpr ⟨hG,ha⟩).trans (le_add_of_nonneg_right zero_le_one)
  · rw [hmean]
    linarith only [hs]
  · rw [hmean,sub_self]
    simp [testEnergy]
    positivity
  · rw [hmean,sub_self]
    simp [testCross,testEnergy]
    exact sq_nonneg _
  · exact hm.trans (by linarith only [he,mul_nonneg he hG,hsmall])

end SarnakK.WeightedDescent.Harmonic
