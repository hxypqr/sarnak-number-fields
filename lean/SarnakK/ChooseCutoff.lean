module

public import SarnakK.LiftRegion

/-!
# An explicit choice of the cutoff

Fixing the density and the target mass first gives a positive permissible
error. No asymptotic notation is needed in the finite graph argument.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet

def spectralCut (C d σ : ℝ) : ℝ :=
  min 1 (min (1 / (2 * C) * d ^ 3 / 2) (coreMass C d ^ 2 * σ ^ 4 / 200))

def errorLimit (C d σ : ℝ) : ℝ :=
  let a := spectralCut C d σ
  min (d / 2) (min (a ^ 2 / 2) (a ^ 4 / (4 * C)))

theorem spectralCut_pos {C d σ : ℝ} (hc : 0 < C) (hd : 0 < d) (hs : 0 < σ) :
    0 < spectralCut C d σ := by
  have hk := coreMass_pos hc hd
  unfold spectralCut
  exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))

theorem errorLimit_pos {C d σ : ℝ} (hc : 0 < C) (hd : 0 < d) (hs : 0 < σ) :
    0 < errorLimit C d σ := by
  have ha := spectralCut_pos hc hd hs
  unfold errorLimit
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

theorem choose_cutoff {C d σ ε : ℝ} (hc : 0 < C) (hd : 0 < d) (hs : 0 < σ)
    (he : 0 ≤ ε) (hsmall : ε ≤ errorLimit C d σ) :
    CutoffBounds C d ε (spectralCut C d σ) σ := by
  have ha := spectralCut_pos hc hd hs
  have h1 : spectralCut C d σ ≤ 1 := min_le_left _ _
  have h2 : spectralCut C d σ ^ 2 ≤ spectralCut C d σ := by
    rw [sq]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : spectralCut C d σ ≤ 1 / (2 * C) * d ^ 3 / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h4 : spectralCut C d σ ≤ coreMass C d ^ 2 * σ ^ 4 / 200 :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨h₀,h₁,h₂⟩ := (show ε ≤ d / 2 ∧ ε ≤ spectralCut C d σ ^ 2 / 2 ∧
      ε ≤ spectralCut C d σ ^ 4 / (4 * C) by
    simpa only [errorLimit, le_min_iff] using hsmall)
  refine ⟨hc,hd,he,ha,hs,?_,?_,?_,?_,h2.trans h4⟩
  · linarith only [h₀]
  · linarith only [h₁]
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4 * C)).mp h₂
  · linarith only [h2, h3]

end SarnakK.RobustSet
