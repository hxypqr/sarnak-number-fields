module

public import SarnakK.HeckeBridgeProfiles
public import SarnakK.CharBridgeBump
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A smooth second prime mark

The two radii determine an explicit smooth product cutoff. They
are coordinates in the archimedean space divided by the prime
radius. It equals one on the entire smaller closed ball.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Frequency
local notation "V" => mixedEmbedding.mixedSpace K

def smoothWeight (w : ContDiffBump (1 : V)) (u : ℕ) (q : 𝓞 K) : ℝ :=
  windowBump w (((2^u : ℕ) : ℝ)⁻¹ • arch K q)

def smoothMass (A : BallSupply K) (w : ContDiffBump (1 : V)) (u : ℕ) : ℝ :=
  ∑ q ∈ A.T (2^u), smoothWeight w u q / ‖normN q‖

def smoothMark (A : BallSupply K) (w : ContDiffBump (1 : V)) (u : ℕ) (n : 𝓞 K) : ℂ :=
  weightedMark (A.T (2^u)) (fun q => smoothWeight w u q / smoothMass A w u) n

theorem smoothWeight_bounds (w : ContDiffBump (1 : V)) (u : ℕ) (q : 𝓞 K) :
    0 ≤ smoothWeight w u q ∧ smoothWeight w u q ≤ 1 := ⟨windowBump_nonneg w _,windowBump_le_one w _⟩

theorem smoothWeight_inner {A : BallSupply K} {w : ContDiffBump (1 : V)}
    (ha : A.r ≤ w.rIn) {u : ℕ} {q : 𝓞 K} (hq : q ∈ A.T (2^u)) :
    smoothWeight w u q = 1 := by
  exact windowBump_inner w ((Metric.mem_ball.mp ((A.full _ q).mp hq).2.2).le.trans ha)

theorem smoothMass_bounds (A : BallSupply K) (w : ContDiffBump (1 : V)) (u : ℕ) :
    0 ≤ smoothMass A w u ∧ smoothMass A w u ≤ realMass (A.T (2^u)) := by
  refine ⟨Finset.sum_nonneg fun q _ => div_nonneg (smoothWeight_bounds w u q).1
    (norm_nonneg _),Finset.sum_le_sum fun q _ => ?_⟩
  exact div_le_div_of_nonneg_right (smoothWeight_bounds w u q).2 (norm_nonneg _)

theorem smoothMass_inner {A H : BallSupply K} {w : ContDiffBump (1 : V)}
    (hw : w.rOut < A.r) (hh : H.r ≤ w.rIn) (u : ℕ) :
    realMass (H.T (2^u)) ≤ smoothMass A w u := by
  have hr := (hh.trans w.rIn_lt_rOut.le).trans hw.le
  calc
    _ = ∑ q ∈ H.T (2^u), smoothWeight w u q / ‖normN q‖ := by
      exact Finset.sum_congr rfl fun q hq => by rw [smoothWeight_inner hh hq]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (A.subball H hr _)
      (fun q _ _ => div_nonneg (smoothWeight_bounds w u q).1 (norm_nonneg _))

end SarnakK.PrimeTransfer
