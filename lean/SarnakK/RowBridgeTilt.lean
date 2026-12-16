module

public import SarnakK.RowBridgeScale

/-!
# A single Bernstein temperature for both prime and cell comparisons
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {ε c b : ℝ} {n : ℕ}

/-- Work with a logarithmic upper bound c for the pair of words.
The tilt c/ε is admissible once bc is at most ε². -/
def smallTilt (hε : 0 < ε) (h₈ : ε ≤ 1/8) (hc : 1 ≤ c)
    (hb : 0 ≤ b) (hs : b*c ≤ ε^2) : RowTilt where
  b := b
  t := c/ε
  nonneg := hb
  pos := by positivity
  small := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hε]
    have h := mul_le_mul_of_nonneg_right h₈ hε.le
    nlinarith

theorem primeBudget_tilt (hε : 0 < ε) (hc : 1 ≤ c)
    (hs : b*c ≤ ε^2) (hn : Real.log (2 * (n : ℝ)) ≤ c) (θ : ℝ) :
    primeBudget n b (c/ε) θ 1 ≤ 33*ε + 4*θ := by
  unfold primeBudget
  rw [mul_one (4*θ)]
  refine add_le_add ?_ le_rfl
  rw [div_le_iff₀ (by positivity : 0 < c / ε)]
  calc
    _ ≤ c + 32 * c * (ε^2 / ε^2) := by
      rw [show 2*(c/ε)^2*(4*b)*(4*1) = 32*c*((b*c)/ε^2) by ring]
      have := zero_lt_one.trans_le hc
      gcongr
    _ = 33 * ε * (c/ε) := by field_simp; ring

theorem pair_budget (D : Type) [Fintype D] [Nonempty D] {c : ℝ}
    (hc : Real.log (2 * (Fintype.card D : ℝ)) ≤ c) :
    1 ≤ 2*c ∧ Real.log (2 * (Fintype.card (D × D) : ℝ)) ≤ 2*c := by
  have hm : 1 ≤ (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos (α := D)
  have hlog : (1 : ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hn : 0 < (Fintype.card D : ℝ) := by positivity
  rw [Real.log_mul (by norm_num) hn.ne'] at hc
  refine ⟨by linarith [Real.log_nonneg hm],?_⟩
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by norm_num) (by positivity),
    Real.log_mul hn.ne' hn.ne']
  linarith

end SarnakK.RecordFit
