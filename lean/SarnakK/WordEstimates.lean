module

public import SarnakK.WordLoss
public import SarnakK.BallObservation
public import SarnakK.RowEnclosure

/-!
# A dictionary and a weighted single-test bound suffice

The estimates here involve a single timed point. The auxiliary
randomness representing the CRT mixture is constructed in the proof.
The shifts determine the required size of the observation box, but
do not appear in the single-word estimates.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    {W : ℕ → Set (ℤ → ℂ)} {M : ℝ} {L : UpperBox e Ω R U A}

theorem sample_stationary (L : UpperBox e Ω R U A) (D : BallCodes A)
    (hR : Tendsto R (U : Filter ℕ) atTop) (n : ℕ) (a : 𝓞 K) :
    MeasurePreserving (timedShift e a) (sampleLaw L D n) (sampleLaw L D n) :=
  (L.stationary hR (D.P n) a).smul_measure _

structure WordEstimates (L : UpperBox e Ω R U A) (W : ℕ → Set (ℤ → ℂ)) (M : ℝ) where
  D : BallCodes A
  pick : ∀ n, Y → D.J n
  cost : ℕ → ℕ → Y → ℝ
  finite : ∀ c n, Integrable (cost c n) (sampleLaw L D n)
  nonneg : ∀ c n y, 0 ≤ cost c n y
  small : ∀ c, Tendsto (fun n => ∫ y, cost c n y ∂sampleLaw L D n) atTop (𝓝 0)
  fit : ∀ n, ∀ᵐ y ∂sampleLaw L D n, wordLoss (D.frame e 0) n (L.law (D.P n))
    (centredBox e (M * D.P n)) (pick n) y ≤ cost 0 n y
  test : ∀ c n, ∀ᵐ y ∂sampleLaw L D n, ∀ φ ∈ pulledTests e W c,
    wordTest (D.frame e 0) n (L.law (D.P n)) φ y ≤ cost (c+1) n y

variable (H : WordEstimates L W M) (s : Finset (𝓞 K)) (j : 𝓞 K)

def WordEstimates.pinned (c n : ℕ) (y : Y) : ℝ :=
  (1 + (s.card : ℝ)) * pinCost (H.D.frame e 0) n (H.cost c n) y

theorem WordEstimates.transfer (hR : Tendsto R (U : Filter ℕ) atTop) (c n : ℕ) :
    Integrable (H.pinned s c n) (sampleLaw L H.D n) ∧
    (∫ y, H.pinned s c n y ∂sampleLaw L H.D n) =
      (1 + (s.card : ℝ)) * ∫ y, H.cost c n y ∂sampleLaw L H.D n := by
  obtain ⟨hi,he⟩ := pinCost_transfer (H.D.frame e 0) n (sampleLaw L H.D n)
    (sample_stationary L H.D hR n) _ (H.finite c n)
  refine ⟨hi.const_mul _,?_⟩
  unfold WordEstimates.pinned
  rw [integral_const_mul,he]

theorem WordEstimates.pin_fit (hR : Tendsto R (U : Filter ℕ) atTop)
    (hb : ∀ n : ℕ, cube e n ⊆ centredBox e (M*n) ∧
      ∀ t ∈ s, ∀ p ∈ A.T n, ∀ x ∈ cube e n, x + (t-j)*p ∈ centredBox e (M*n)) (n : ℕ) :
    ∀ᵐ y ∂sampleLaw L H.D n, (ballSample L H.D H.pick s j n y).fit +
      (ballSample L H.D H.pick s j n y).gap s j ≤ H.pinned s 0 n y := by
  let B := H.D.frame e 0
  let _ := B.qall n
  filter_upwards [pin_ae e _ (rowIdeal_ne B n) (sample_stationary L H.D hR n) (H.fit n)]
    with y hy
  have hp := hb (H.D.P n)
  have hh := pin_cost_fit (H.D.frame e s.card) n (L.law (H.D.P n)) Ω j
    (3/4 * (H.D.P n : ℝ)^Module.finrank ℚ K) (H.pick n) _ s hp.1 hp.2 y
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Finset.expect_le_expect fun z _ => hy z

theorem WordEstimates.pin_test (hR : Tendsto R (U : Filter ℕ) atTop) (n : ℕ) :
    ∀ᵐ y ∂sampleLaw L H.D n, ∀ c, ∀ ψ : H.D.J n → 𝓞 K → ℂ,
      (∀ a, ψ a ∈ pulledTests e W c) →
        (ballSample L H.D H.pick s j n y).score ψ ≤ H.pinned s (c+1) n y := by
  refine ae_all_iff.mpr fun c => ?_
  have ht := pin_cost_test (H.D.frame e s.card) n (L.law (H.D.P n)) Ω j
    (3/4 * (H.D.P n : ℝ)^Module.finrank ℚ K) (H.pick n) (sample_stationary L H.D hR n)
    (pulledTests e W c) _ (H.test c n)
  filter_upwards [ht] with y hy ψ hψ
  exact (hy ψ hψ).trans (le_mul_of_one_le_left
    (pinCost_nonneg (H.D.frame e 0) n (H.nonneg _ _) y) (by simp))

def WordEstimates.observation (hR : Tendsto R (U : Filter ℕ) atTop) (hj : j ∈ s)
    (hb : ∀ n : ℕ, cube e n ⊆ centredBox e (M*n) ∧
      ∀ t ∈ s, ∀ p ∈ A.T n, ∀ x ∈ cube e n, x + (t-j)*p ∈ centredBox e (M*n)) :
    BallObservation L W s where
  j := j
  mem := hj
  D := H.D
  pick := H.pick
  loss := H.pinned s
  finite c n := (H.transfer s hR c n).1
  nonneg c n := Eventually.of_forall fun y => mul_nonneg (by positivity)
    (pinCost_nonneg _ _ (H.nonneg c n) y)
  small c := by
    have ht := (H.small c).const_mul (1 + (s.card : ℝ))
    rw [mul_zero] at ht
    exact ht.congr' (Eventually.of_forall fun n => (H.transfer s hR c n).2.symm)
  fit := H.pin_fit s j hR hb
  test := H.pin_test s j hR

end SarnakK.OrdinaryLaw
