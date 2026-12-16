module

public import SarnakK.CharBridgeLogBlend
public import SarnakK.PrimeExpansion

/-!
# A fixed outer window and positive weights on its smaller prime ball
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K
open ColourMatrix Frequency
open scoped ContDiff

variable (A : BallSupply K)

def edgeTest (A : BallSupply K) : C(V,ℂ) :=
  ⟨fun x => windowBump (stripBump A 0) x • (1:ℂ),
    ((strip_smooth A).smooth 0).continuous.smul continuous_const⟩

theorem edgeTest_smooth : ContDiff ℝ ∞ (edgeTest A) :=
  ((strip_smooth A).smooth 0).smul contDiff_const

theorem edgeTest_ball {z : V} (hz : edgeTest A z ≠ 0) :
    z ∈ ball (1:V) A.r := by
  rw [mem_ball]
  contrapose! hz
  change windowBump (stripBump A 0) z • (1:ℂ) = 0
  rw [windowBump_outer _ ((stripBump_inside A _).le.trans hz),zero_smul]

theorem edgeTest_band {z : V} (hz : edgeTest A z ≠ 0) :
    z ∈ mixedBand K 2 := by
  have h := A.inside (edgeTest_ball A hz)
  exact fun v => ⟨by rw [← one_div]; exact (h v).1.le,(h v).2.le⟩

theorem edgeTest_compact : HasCompactSupport (edgeTest A) := by
  have h : Function.support (edgeTest A) ⊆ mixedBand K 2 := fun _ hz => edgeTest_band A hz
  exact (isCompact_mixedBand K 2).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal h (isClosed_mixedBand K 2))

def edgeAtom (Q : ℕ) (p : 𝓞 K) : ℝ :=
  Real.log (Ideal.absNorm (Ideal.span {p}):ℝ) *
    windowBump (stripBump A 0) ((Q:ℝ)⁻¹ • arch K p) / (Q:ℝ)^dK

theorem edgeAtom_inner {P : BallSupply K} {Q : ℕ}
    (h : ball (1:V) P.r ⊆ ball (1:V) (A.r/2)) {p : 𝓞 K} (hp : p ∈ P.T Q) :
    p ∈ A.T Q ∧ edgeAtom A Q p = Real.log (Ideal.absNorm (Ideal.span {p}):ℝ)/(Q:ℝ)^dK := by
  obtain ⟨hQ,he,hp'⟩ := (P.full Q p).mp hp
  have hl := mem_ball.mp (h hp')
  refine ⟨(A.full _ _).mpr ⟨hQ,he,mem_ball.mpr (hl.trans (half_lt_self A.pos))⟩,?_⟩
  rw [edgeAtom,windowBump_inner _ (hl.le.trans (le_max_left _ _)),mul_one]

end SarnakK.PrimeTransfer
