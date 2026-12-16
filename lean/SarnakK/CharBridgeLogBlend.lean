module

public import SarnakK.CharBridgeBandLog

/-! # The logarithm-corrected smooth test on a dyadic prime window -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open Metric

def logScale (d u : ℕ) := (max 1 (Real.log (((2:ℝ)^u)^d)))⁻¹

theorem logScale_abs (d u : ℕ) : ‖logScale d u‖ ≤ 1 := by
  have h := le_max_left (1:ℝ) (Real.log (((2:ℝ)^u)^d))
  unfold logScale
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le h))]
  exact inv_le_one_of_one_le₀ h

def logBlend (A : BallSupply K) (u : ℕ) (z : V) : ℂ :=
  (windowBump (stripBump A u) z * (logScale dK u *
     safeInv (1 + logScale dK u * bandLog z))) • (1:ℂ)

theorem logBlend_smooth (A : BallSupply K) : PolySmooth (logBlend A) := by
  have hp : PolySmooth (fun u (_ : V) => logScale dK u) :=
    PolySmooth.param (A:=1) (m:=0) le_rfl (fun u => by simpa using logScale_abs dK u)
  have h : PolySmooth (fun u (z : V) => 1 + logScale dK u * bandLog z) :=
    (PolySmooth.fixed contDiff_const).add (hp.mul (PolySmooth.fixed bandLog_smooth))
  refine ((strip_smooth A).mul
    (hp.mul (h.comp_bounded safeInv_smooth ?_))).smul (PolySmooth.fixed contDiff_const)
  intro R hR
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:V) R).exists_bound_of_continuousOn
    (bandLog_smooth (K:=K)).continuous.continuousOn
  refine ⟨1+M,?_⟩
  intro u z hz
  refine (norm_add_le _ _).trans (add_le_add (norm_one.le) ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (logScale_abs _ _)).trans
    (hM z (by rwa [mem_closedBall,dist_zero_right]))

def stripTest (A : BallSupply K) (u : ℕ) : C(V,ℂ) :=
  ⟨logBlend A u,((logBlend_smooth A).smooth u).continuous⟩

theorem stripTest_ball (A : BallSupply K) (u : ℕ) {z : V} (hz : stripTest A u z ≠ 0) :
    z ∈ ball (1:V) A.r := by
  rw [mem_ball]
  contrapose! hz
  change logBlend A u z = 0
  rw [logBlend,windowBump_outer _ ((stripBump_inside A u).le.trans hz),zero_mul,zero_smul]

theorem stripTest_band (A : BallSupply K) (u : ℕ) {z : V} (hz : stripTest A u z ≠ 0) :
    z ∈ mixedBand K 2 := by
  have h := A.inside (stripTest_ball A u hz)
  exact fun v => ⟨by rw [← one_div]; exact (h v).1.le,(h v).2.le⟩

theorem stripTest_compact (A : BallSupply K) (u : ℕ) : HasCompactSupport (stripTest A u) := by
  have h : Function.support (stripTest A u) ⊆ mixedBand K 2 := fun _ hz => stripTest_band A u hz
  exact (isCompact_mixedBand K 2).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal h (isClosed_mixedBand K 2))

end SarnakK.PrimeTransfer