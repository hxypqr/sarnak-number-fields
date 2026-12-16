module

public import SarnakK.RowBridgePrefix
public import SarnakK.IdealLaw

/-!
# From prefix dictionaries to one local dictionary

Only the variance in the finite residue ring, the weighted average
of the individual prefix errors, and the sum of their coding costs
enter the estimate. The normalized word and the full marked error
are constructed here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    {W : ℕ → Set (ℤ → ℂ)} {M : ℝ} {L : UpperBox e Ω R U A}

structure PrefixFit (L : UpperBox e Ω R U A) where
  P : ℕ → ℕ
  large : Tendsto P atTop atTop
  available : ∀ n, Nonempty ↥(A.T (P n))
  B : ℕ → PrefixBook K
  coprime : ∀ n, ∀ p ∈ A.T (P n), IsCoprime (B n).q (Ideal.span {p})
  rate : Tendsto (fun n => (B n).cost * Real.log (P n : ℝ) /
    (P n : ℝ)^Module.finrank ℚ K) atTop (𝓝 0)
  variance : Tendsto (fun n => (B n).variance) atTop (𝓝 0)
  pick : ∀ n, Y → ∀ i, (B n).J i
  finite : ∀ n, Integrable
    ((B n).inputLoss e (A.T (P n)) (P n) (L.law (P n)) (pick n))
    (unitMass (L.law (P n) : Measure Y))
  small : Tendsto (fun n =>
    ∫ y, (B n).inputLoss e (A.T (P n)) (P n) (L.law (P n)) (pick n) y
      ∂unitMass (L.law (P n) : Measure Y)) atTop (𝓝 0)

variable (H : PrefixFit L)

def PrefixFit.codes : BallCodes A where
  P := H.P
  large := H.large
  available := H.available
  J n := (H.B n).Code
  codes n := (H.B n).codeType
  oneCode n := (H.B n).inhabited
  f n := (H.B n).word
  bounded := Eventually.of_forall fun n => (H.B n).word_bound
  rate := by
    refine H.rate.congr' (Eventually.of_forall fun n => ?_)
    have he := (H.B n).cost_eq
    exact congrArg (fun u : ℝ => u * Real.log (H.P n : ℝ) /
      (H.P n : ℝ)^Module.finrank ℚ K) he.symm

def PrefixFit.extra (n : ℕ) : Y → ℝ :=
  prefixCost e (A.T (H.P n)) (H.P n) (H.B n).ne (H.B n).defect

theorem PrefixFit.extra_nonneg (n : ℕ) (y : Y) : 0 ≤ H.extra n y :=
  Finset.expect_nonneg fun _ _ => mul_nonneg (traceWeight_nonneg _ _ _) (abs_nonneg _)

theorem PrefixFit.extra_bound (hR : Tendsto R (U : Filter ℕ) atTop) (n : ℕ) :
    Integrable (H.extra n) (sampleLaw L H.codes n) ∧
    (∫ y, H.extra n y ∂sampleLaw L H.codes n) ≤ Real.sqrt (H.B n).variance := by
  let _ := (H.B n).residue
  have hc : IsCoprime (H.B n).q (rowIdeal (H.codes.frame e 0) n) :=
    IdealLaw.coprime_all _ (principalRow (A.T (H.P n)))
      (fun i => H.coprime n i.val i.property)
  have hh := sample_prefixCost L H.codes hR n (H.B n).ne hc (H.B n).defect
  exact ⟨hh.1,hh.2.trans_le (H.B n).defect_le⟩

theorem PrefixFit.extra_small (hR : Tendsto R (U : Filter ℕ) atTop) :
    Tendsto (fun n => ∫ y, H.extra n y ∂sampleLaw L H.codes n) atTop (𝓝 0) := by
  have hv := H.variance.sqrt
  rw [Real.sqrt_zero] at hv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun n => integral_nonneg (H.extra_nonneg n)) (fun n => (H.extra_bound hR n).2)

set_option maxHeartbeats 1000000 in
def PrefixFit.block (hR : Tendsto R (U : Filter ℕ) atTop) : BlockFit L where
  D := H.codes
  pick n := (H.B n).encode e (H.pick n)
  error n y := (H.B n).inputLoss e (A.T (H.P n)) (H.P n) (L.law (H.P n)) (H.pick n) y +
    H.extra n y
  finite n := (H.finite n).add (H.extra_bound hR n).1
  nonneg n y := add_nonneg ((H.B n).inputLoss_nonneg _ _ _ _ _ y) (H.extra_nonneg _ _)
  small := by
    have ht := H.small.add (H.extra_small hR)
    rw [zero_add] at ht
    exact ht.congr' (Eventually.of_forall fun n =>
      (integral_add (H.finite n) (H.extra_bound hR n).1).symm)
  fits n := Eventually.of_forall fun y =>
    (H.B n).square_le e (A.T (H.P n)) (H.P n) (L.law (H.P n)) (H.pick n) y

end SarnakK.OrdinaryLaw
