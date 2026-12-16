module

public import SarnakK.SignBridgeFit
public import SarnakK.RaisingBridgeWitness

/-!
# The same finite lifting samples suffice for the sign endpoint

The two diagonal terms are absorbed in the cardinality budget.
All conditional moments come from the finite sample, including
the lower side of the label error before the raising estimate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable {Ω P Q T F S : Finset (𝓞 K)} {A : 𝓞 K → ℂ} {next : (𝓞 K → ℂ) → Prop}
    {long : ℝ → Prop} {e a H M b ε c : ℝ} {U : Fin 4 → Set (Space Ω)}
    {D V W : Set (𝓞 K → ℂ)}

def HasSample (P : Finset (𝓞 K)) (D : Set Test) {V : Set Test}
    {M : ℝ} (Y : AtomWindow V M) (A : Test) (a H e : ℝ) : Prop :=
  ∃ ι κ ν : Type, ∃ (_ : Fintype ι) (_ : Fintype κ) (_ : Fintype ν),
    ∃ E : LiftExperiment ι κ ν, Nonempty (WaveSample E P D Y A a H e)

set_option maxHeartbeats 1400000 in
theorem HasSample.step {Y : AtomWindow V M} (h : HasSample P D Y A a H e)
    (l : Layers Ω P Q T F S) (Y₀ : AtomWindow D M) (Y₁ : AtomWindow W M)
    (hh : ∀ p ∈ P, ∀ d ∈ D, WaveCost W b (primePull p d))
    (hA : WaveCost D a A) (ha : a ≤ H) (hM : 0 ≤ M)
    (hε : 0 < ε) (he : 0 ≤ e) (he' : e ≤ 1)
    (hsmall : 4 * e * (H*M) + 6 * e ≤ ε) (hcard : 2 * (H*M)^2 ≤ e * P.card)
    (hw : ∀ C, WaveCost V H C → Action Ω P Q T F S A C next long ε c U) :
    Nonempty (Step Ω P Q T F S A next long ε c U) := by
  obtain ⟨ι,κ,ν,fi,fk,fn,E,⟨s⟩⟩ := h
  obtain ⟨L⟩ := s.lift l.left l.p l.size Y₀ Y₁ hh hA ha le_rfl
  have hsup (n) : ‖A n‖ ≤ H := (Y₀.sup hA n).trans ha
  refine (hw s.C s.output).step l L hε he he' (mul_nonneg (hA.nonneg.trans ha) hM)
    hsmall hcard (testEnergy_window (Y₀.support hA) hsup Y₀.mass) ?_
    (s.marked.estimate s.nonneg s.single)
  intro i
  exact pull_energy_window (P:=P) (fun p hp x hx =>
    Y₀.support hA _ (Y₀.pull_sites Y₁ hh p hp x hx)) hsup Y₁.mass i.val i.property

end SarnakK.WeightedDescent.Harmonic
