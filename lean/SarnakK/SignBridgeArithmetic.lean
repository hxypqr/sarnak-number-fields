module

public import SarnakK.SignBridgeProfile

/-!
# Passing finite weighted sums to an ordinary law

The input allows each lattice centre to choose its own test. The value
at zero is exactly the value of the arithmetic Liouville weight there.
Only the prime labels have to be nonzero.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
local notation "dK" => Module.finrank ℚ K
local notation "Y" => TimedOrbit K

def markAt (T : Finset (𝓞 K)) (n : 𝓞 K) : ℝ :=
  𝔼 p : ↥T, (Ideal.absNorm (Ideal.span ({p.val} : Set (𝓞 K))) : ℝ) *
    if p.val ∣ n then 1 else 0

def markedSignSum (e : Coordinates K) (T : Finset (𝓞 K)) (P : ℕ) (n : 𝓞 K)
    (φ : Test) : ℝ :=
  ‖𝔼 i ∈ cube e P, (markAt T (n+i) : ℂ) * ((weight .liouville (n+i) : ℂ) * φ i)‖

variable (e : Coordinates K) (T : Finset (𝓞 K)) (P : ℕ)

theorem traceWeight_at (hT : ∀ p ∈ T, p ≠ 0) (n i : 𝓞 K) :
    traceWeight e T (timedShift e i (0,state e n)) = markAt T (n+i) := by
  have he : timedShift e i (0,state e n) = (0,state e (n+i)) := by
    rw [state_add]
    rfl
  rw [he]
  unfold traceWeight markAt
  refine Finset.expect_congr rfl fun p _ => ?_
  rw [markBase_timedData e p.val (hT p.val p.property)]
  exact congrArg (fun a : ℝ => (Ideal.absNorm (Ideal.span {p.val}) : ℝ) * a)
    (dividesState_state e p.val (hT p.val p.property) (n+i))

theorem traceProfile_at (hT : ∀ p ∈ T, p ≠ 0) (n : 𝓞 K) (φ : Test) :
    traceProfile e T P (state e n) φ = markedSignSum e T P n φ := by
  simp only [traceProfile,traceTest,timedSign,traceWeight_at e T hT,
    readSign_state_integral,markedSignSum]

theorem traceMaximum_at (hT : ∀ p ∈ T, p ≠ 0) (S : Set Test)
    (hs : S.Nonempty) (hc : IsCompact (closure S))
    (A : Finset (𝓞 K)) (R B : ℝ)
    (h : ∀ φ : 𝓞 K → Test, (∀ n, φ n ∈ S) →
      (∑ n ∈ A, markedSignSum e T P n (φ n)) ≤ B) :
    (∑ n ∈ A, traceMaximum e T P S hc (timedState e R n)) ≤ B := by
  refine sum_max_of_selections A (fun n => traceProfile e T P (state e n)) hs hc
    (fun n => continuous_traceProfile_test e T P (state e n)) ?_
  intro φ hφ
  simp only [traceProfile_at e T P hT]
  exact h φ hφ

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)}

theorem TimedSamples.maximal_sign_bound (h : TimedSamples e Ω R l μ)
    (hR : Tendsto R l atTop) (hT : ∀ p ∈ T, p ≠ 0) (S : Set Test)
    (hs : S.Nonempty) (hc : IsCompact (closure S)) {B : ℝ}
    (hb : ∀ᶠ X : ℝ in atTop, ∀ φ : 𝓞 K → Test, (∀ n, φ n ∈ S) →
      (∑ n ∈ region e Ω X, markedSignSum e T P n (φ n)) ≤ B * X ^ dK) :
    (∫ y, traceMaximum e T P S hc y ∂μ) ≤ B := by
  refine le_of_tendsto (h (traceMaximum e T P S hc)) ?_
  filter_upwards [hR.eventually hb,hR.eventually (eventually_gt_atTop 0)] with j hj hp
  exact (div_le_iff₀ (pow_pos hp _)).mpr (traceMaximum_at e T P hT S hs hc _ _ _ hj)

end SarnakK.OrdinaryLaw
