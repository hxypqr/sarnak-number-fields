module

public import SarnakK.PrefixBridgeLimit
public import SarnakK.PrefixBridgeCodes
public import SarnakK.SourceEstimate

/-!
# Combining prefix observations across scales

The source radius is fixed. No joint code is assumed in the input.
The normalized error of the combined observation follows from the
window errors and a second moment on a finite quotient.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    {L : UpperBox e Ω R U A}

def PrefixCards.variance {ι : Type} [Fintype ι] {D : PrefixBundle e ι}
    (B : PrefixCards D) : ℝ :=
  letI := B.residue
  𝔼 z : 𝓞 K ⧸ B.q, ((∑ i, B.W.read B.le z i) - 1)^2

structure PrefixScheme (L : UpperBox e Ω R U A) where
  P : ℕ → ℕ
  large : Tendsto P atTop atTop
  available : ∀ n, Nonempty ↥(A.T (P n))
  I : ℕ → Type
  [finite : ∀ n, Fintype (I n)]
  [inh : ∀ n, Nonempty (I n)]
  D : ∀ n, PrefixBundle e (I n)
  B : ∀ n, PrefixCards (D n)
  decode : ∀ n, (B n).decodes (P n) (L.law (P n))
  along : ∀ n i, IsCoprime ((B n).W.q i) (Ideal.span {(D n).d i})
  across : ∀ n, ∀ p ∈ A.T (P n), ∀ i, IsCoprime ((B n).W.q i) (Ideal.span {p})
  Ψ : ∀ n, I n → Set (Fin (Module.finrank ℚ K) → ℝ)
  ν : ∀ n, I n → FiniteMeasure (TimedOrbit K)
  samples : ∀ n i, TimedSamples e (Ψ n i) R (U : Filter ℕ) (ν n i : Measure (TimedOrbit K))
  bounded : ∀ n i, Bornology.IsBounded (Ψ n i)
  cover : ∀ n i, closedBall 0 (3 * L.B) ⊆ (timeMul e ((D n).d i)) ⁻¹' (Ψ n i)
  rate : Tendsto (fun n => (B n).book.cost * Real.log (P n : ℝ) /
    (P n : ℝ)^Module.finrank ℚ K) atTop (𝓝 0)
  variance : Tendsto (fun n => (B n).variance) atTop (𝓝 0)
  small : Tendsto (fun n => 𝔼 p : ↥(A.T (P n)), (D n).windowCost (ν n) p.val) atTop (𝓝 0)

variable (S : PrefixScheme L)

def PrefixScheme.codes : BallCodes A := by
  letI := S.finite
  letI := S.inh
  exact {
    P := S.P
    large := S.large
    available := S.available
    J := fun n => (S.B n).book.Code
    codes := fun n => (S.B n).book.codeType
    oneCode := fun n => (S.B n).book.inhabited
    f := fun n => (S.B n).book.word
    bounded := Eventually.of_forall fun n => (S.B n).book.word_bound
    rate := by
      refine S.rate.congr' (Eventually.of_forall fun n => ?_)
      exact congrArg (fun z : ℝ => z * Real.log (S.P n : ℝ) /
        (S.P n : ℝ)^Module.finrank ℚ K) (S.B n).book.cost_eq.symm
  }

def PrefixScheme.observation (n : ℕ) : Y → ℝ :=
  letI := S.finite n
  (S.D n).observe

def PrefixScheme.pick (n : ℕ) : Y → S.codes.J n := by
  letI := S.finite n
  letI := S.inh n
  exact (S.B n).encode

theorem PrefixScheme.read_words (n : ℕ) :
    ∀ᵐ y ∂(L.law (S.codes.P n) : Measure Y), ∀ x ∈ cube e (S.codes.P n),
      S.codes.f n (S.pick n y) x = S.observation n (timedShift e x y) := by
  let _ := S.finite n
  let _ := S.inh n
  exact (S.B n).word_eq (L.samples (S.P n)) (S.decode n)

set_option maxHeartbeats 1200000 in
theorem PrefixScheme.source_mean (hR : Tendsto R (U : Filter ℕ) atTop)
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
    (hμ : TimedSamples e (closedBall 0 (3*L.B)) R (U : Filter ℕ) μ) :
    Tendsto (fun n => sourceMean e (A.T (S.codes.P n)) μ (S.observation n)) atTop (𝓝 0) := by
  let _ := S.finite
  let hb := (convex_closedBall (0 : V) (3*L.B)).addHaar_frontier volume
  have hs := hμ.stationary isBounded_closedBall hb hR
  refine prefix_source_limit S.D (fun n => A.T (S.P n)) S.available hμ hb hR
    S.Ψ S.ν S.samples S.bounded S.cover ?_ ?_ S.small ?_
  · exact fun n i => Eventually.of_forall ((S.B n).W.dilate i _ (S.along n i))
  · exact fun n p hp => Eventually.of_forall fun y i =>
      (S.B n).W.dilate i p (S.across n p hp i) y
  · have ht := S.variance.const_mul (μ.real Set.univ)
    rw [mul_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    let _ := (S.B n).residue
    exact ((S.B n).W.defect_eq (S.B n).ne (S.B n).le hμ hs).symm

end SarnakK.OrdinaryLaw
