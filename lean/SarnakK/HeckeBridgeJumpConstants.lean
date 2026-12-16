module

public import SarnakK.HeckeBridgeWaveJump

/-!
# Tolerances for a single change of length

The number of descent steps is fixed by the initial energy bound and
the correlation threshold. Once it is fixed, the removal tolerance can
be used unchanged as the lower bound for an output atom.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer

structure JumpParameters (δ M T c G : ℝ) where
  m : ℕ
  ε : ℝ
  e : ℝ
  v : ℝ
  εpos : 0 < ε
  epos : 0 < e
  vpos : 0 < v
  small : ε ≤ δ / 4
  drop : 4 * ε ≤ (δ / 4)^2 / M
  budget : 12 * (m : ℝ) * ε ≤ δ
  steps : T < (m : ℝ) * ((δ / 4)^2 / M / 2)
  unit : e ≤ 1
  lift : 5 * (4 * e * G + 4 * e) ≤ ε
  cost : residualCost c 1 m * v ≤ ε

theorem jump_parameters_uniform {δ M T : ℝ}
    (hδ : 0 < δ) (hM : 0 < M) (hT : 0 ≤ T) :
    ∃ m : ℕ, ∀ c G : ℝ, 0 ≤ G → ∃ d : JumpParameters δ M T c G, d.m = m := by
  let d := (δ / 4)^2 / M
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (T / (d / 2))
  have hm' : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  refine ⟨m,?_⟩
  intro c G hG
  obtain ⟨ε,hε,hε'⟩ := exists_between (by positivity :
    0 < min (δ / 4) (min (d / 4) (δ / (12 * (m : ℝ)))))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hε'
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₂
  obtain ⟨e,he,he'⟩ := exists_between (by positivity : 0 < min 1 (ε / (20 * (G+1))))
  obtain ⟨hu,hl⟩ := lt_min_iff.mp he'
  have hc : 0 < residualCost c 1 m := by unfold residualCost; positivity
  refine ⟨⟨m,ε,e,ε / residualCost c 1 m,hε,he,by positivity,h₁.le,?_,?_,
    (div_lt_iff₀ (half_pos hd)).mp hm,hu.le,?_,?_⟩,rfl⟩
  · change 4 * ε ≤ d
    linarith only [h₂]
  · rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 12 * (m : ℝ))).mp h₃).le
  · linarith only [(lt_div_iff₀ (by positivity : 0 < 20 * (G+1))).mp hl]
  · exact (mul_div_cancel₀ ε hc.ne').le

theorem jump_parameters {δ M T c G : ℝ}
    (hδ : 0 < δ) (hM : 0 < M) (hT : 0 ≤ T) (hG : 0 ≤ G) :
    Nonempty (JumpParameters δ M T c G) := by
  obtain ⟨m,h⟩ := jump_parameters_uniform hδ hM hT
  exact ⟨(h c G hG).choose⟩

end SarnakK.PrimeTransfer

