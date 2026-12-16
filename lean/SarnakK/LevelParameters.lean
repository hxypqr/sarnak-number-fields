module

public import SarnakK.ScoreFactor

/-!
# Choice of parameters at a prescribed finite height

The input test may have norm as large as R. The bottom bound is B.
Fix the parameters before seeing any particular test or prime piece.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Amplification

structure Parameters (J : ℕ) (B R u : ℝ) where
  t : ℝ
  δ : ℝ
  N : ℕ
  t_pos : 0 < t
  t_le : t ≤ 1/8
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  levels : 4 * (J : ℝ) * t ≤ 1
  steps : 1 ≤ (N : ℝ) * δ ^ 5
  small : 2 ^ J * B * 2 ^ J * δ <
    (t ^ 2 / (200 * (((2 * J : ℕ) : ℝ) + 1))) ^ (2 * J + 1)
  target : B * δ ^ 2 ≤ u / R

theorem parameters_exist {J : ℕ} (hJ : 2 ≤ J) {B R u : ℝ} (hB : 0 < B)
    (hR : 0 < R) (hu : 0 < u) : Nonempty (Parameters J B R u) := by
  let t := 1 / (4 * (J : ℝ))
  have hj : 2 ≤ (J : ℝ) := by exact_mod_cast hJ
  have hpos : 0 < (J : ℝ) := by linarith
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/8 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8) (by linarith : (8:ℝ) ≤ 4 * (J:ℝ))
  let C := 2 ^ J * B * 2 ^ J
  let E := (t ^ 2 / (200 * (((2 * J : ℕ) : ℝ) + 1))) ^ (2 * J + 1)
  have hC : 0 < C := by unfold C; positivity
  have hE : 0 < E := by unfold E; positivity
  obtain ⟨δ, hδ, hmin⟩ := exists_between (show 0 < min 1 (min (E/C) (u/R/B)) by positivity)
  obtain ⟨hδ', hx⟩ := lt_min_iff.mp hmin
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / δ ^ 5)
  refine ⟨⟨t,δ,N,ht,ht',hδ,hδ'.le,?_,?_,?_,?_⟩⟩
  · unfold t
    exact le_of_eq (by field_simp)
  · exact ((div_lt_iff₀ (by positivity : 0 < δ ^ 5)).mp hN).le
  · exact (mul_comm C δ).le.trans_lt ((lt_div_iff₀ hC).mp h₁)
  · have hh : δ ^ 2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_right hδ.le hδ'.le
    exact (mul_le_mul_of_nonneg_left hh hB.le).trans
      ((mul_comm B δ).le.trans_lt ((lt_div_iff₀ hB).mp h₂)).le

end SarnakK.Amplification
