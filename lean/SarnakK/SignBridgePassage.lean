module

public import SarnakK.SignBridgeSample
public import SarnakK.SignBridgeAtoms
public import SarnakK.SignBridgeFrozen

/-!
# Sign descent from four dictionaries and a lifting sample

Every pull, support bound, Gram test and removal estimate is imposed
on the dictionaries. Real combinations and subtraction are handled
by the budget recurrence. The sampling input is the finite experiment
used for raising, with no hypothesis on conditioned moments.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

def Supported (D : Set Test) (S : Finset (𝓞 K)) : Prop :=
  ∀ X ∈ D, ∀ n ∉ S, X n = 0

structure Passage (Ω P Q T F S : Finset (𝓞 K)) (D D' : Set Test)
    (long : ℝ → Prop) (a a' ε c : ℝ) (U : Fin 4 → Set (Space Ω)) where
  V : Set Test
  W : Set Test
  R : Set Test
  M : ℝ
  H : ℝ
  b : ℝ
  e : ℝ
  win : AtomWindow D M
  upper : AtomWindow V M
  lower : AtomWindow W M
  nonneg : 0 ≤ M
  growth : a ≤ H
  pullCost : 0 ≤ b
  next : a + b * H ≤ a'
  precision : 0 ≤ e
  small : e ≤ 1
  budget : 4 * e * (H*M) + 6 * e ≤ ε
  diagonal : 2 * (H*M)^2 ≤ e * P.card
  nested : D ⊆ D'
  base : ∀ X ∈ D, Fits Ω P X
  first : ∀ X ∈ V, Fits Ω P X
  second : ∀ X ∈ V, Fits Ω Q X
  smaller : Supported W S
  larger : Supported R F
  leftPull : ∀ p ∈ P, ∀ X ∈ V, WaveCost D' b (primePull p X)
  rightPull : ∀ q ∈ Q, ∀ X ∈ V, WaveCost R b (primePull q X)
  shrink : ∀ p ∈ P, ∀ X ∈ D, WaveCost W b (primePull p X)
  original : GramAtoms Ω T P D a c U
  left : GramAtoms Ω T Q D' (b*H) c U
  right : GramAtoms Ω T P R (b*H) c U
  remove : RemovalAtoms Ω T W (b*a) ε
  longer : Accepts Ω T R (b*H) long
  sample : ∀ A, WaveCost D a A → HasSample P D upper A a H e

variable {Ω P Q T F S : Finset (𝓞 K)} {A : 𝓞 K → ℂ} {D D' : Set (𝓞 K → ℂ)}
    {long : ℝ → Prop} {a a' ε c : ℝ} {U : Fin 4 → Set (Space Ω)}

omit [NumberField K] in
theorem Supported.wave (h : Supported D F) (hA : WaveCost D a A) :
    ∀ n ∉ F, A n = 0 := fun n hn => hA.vanishes fun X hx => h X hx n hn

set_option maxHeartbeats 1400000 in
theorem Passage.step (h : Passage Ω P Q T F S D D' long a a' ε c U)
    (l : Layers Ω P Q T F S) (hε : 0 < ε) (hs : Supported D' F)
    (hA : WaveCost D a A) :
    Nonempty (Step Ω P Q T F S A (WaveCost D' a') long ε c U) := by
  refine (h.sample A hA).step l h.win h.lower h.shrink hA h.growth h.nonneg hε
    h.precision h.small h.budget h.diagonal ?_
  intro C hc
  have h₀ := wave_lower l.left l.p hA h.pullCost h.shrink
  have h₁ := wave_lower l.left l.p hc h.pullCost h.leftPull
  have h₂ := wave_lower l.right l.q hc h.pullCost h.rightPull
  have hb := fits_wave hA h.base
  have ha := hA.mono h.nested
  exact ⟨hb,fits_wave hc h.first,fits_wave hc h.second,hs.wave ha,h.smaller.wave h₀,
    hs.wave h₁,h.larger.wave h₂,h.remove.remove h₀ hb.lower_inWindow,h.longer _ h₂,
    .increase h.next (ha.sub h₁),h.original.controlled hA,h.left.controlled h₁,
    h.right.controlled h₂⟩

structure Route (Ω T F : Finset (𝓞 K)) (long : ℝ → Prop) (M ε c : ℝ)
    (m : ℕ) (U : Fin 4 → Set (Space Ω)) where
  P : Finset (𝓞 K)
  Q : Finset (𝓞 K)
  S : Finset (𝓞 K)
  D : ℕ → Set Test
  a : ℕ → ℝ
  layers : Layers Ω P Q T F S
  cost : volume T S ≤ M
  support : ∀ n ≤ m, Supported (D n) F
  move : ∀ n < m, Passage Ω P Q T F S (D n) (D (n+1)) long (a n) (a (n+1)) ε c U

theorem Route.chain {M δ : ℝ} {m : ℕ} (h : Route Ω T F long M ε c m U)
    (hε : 0 < ε) (hA : WaveCost (h.D 0) (h.a 0) A) :
    Chain Ω T F A long M δ ε c m U := by
  exact ⟨h.P,h.Q,h.S,h.layers,h.cost,fun n => WaveCost (h.D n) (h.a n),hA,
    fun n hn _ ha => (h.support n hn).wave ha,
    fun n hn _ ha _ => (h.move n hn).step h.layers hε (h.support _ hn) ha⟩

end SarnakK.WeightedDescent.Harmonic
