module

public import SarnakK.RowSignZero

/-!
# Normalization of a dense support through the constant cube word
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

variable {A G : Type} [AddCommGroup A] [AddCommGroup G] [Fintype G]
variable {B : Finset A} {ρ : A →+ G} {C : ℝ}

omit [AddCommGroup G] [Fintype G] in
theorem complexCubeSum_one (B : Finset A) (s : ℕ) :
    complexCubeSum B s (fun _ => 1) = ((cubesIn B s).card : ℝ) := by
  simp [complexCubeSum,vertexConj]

/-- The density lower bound is raised to the full cube exponent.
No shape assumption on the support enters this estimate. -/
theorem complexCubeSum_dense (hB : PreservesDiff B ρ) (hC : 0 < C)
    (hd : (Fintype.card G : ℝ) ≤ C * B.card) (n : ℕ) :
    (Fintype.card G : ℝ) ^ (n+2) ≤
      C ^ (2^(n+1) : ℕ) * ((cubesIn B (n+1)).card : ℝ) := by
  let F := extendZero B ρ (fun _ => 1)
  have h₁ : (C⁻¹)^(2^(0+1) : ℕ) ≤ gowersPower 0 F := by
    simp only [gowersPower,F,Fintype.expect_eq_sum_div_card,extendZero_sum hB,
      Finset.sum_const,nsmul_eq_mul,mul_one,norm_div,Complex.norm_natCast]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [le_div_iff₀ (by positivity),inv_mul_le_iff₀ hC]
    exact hd
  have h := le_gowersPower_of_le (f := F) (inv_pos.mpr hC).le (Nat.zero_le n) h₁
  unfold F at h
  rwa [complexPower_extendZero hB,complexCubeSum_one,le_div_iff₀ (by positivity),
    inv_pow,inv_mul_le_iff₀ (by positivity)] at h

theorem complexBoxUniformity_dense (hB : PreservesDiff B ρ) (hC : 0 < C)
    (hd : (Fintype.card G : ℝ) ≤ C * B.card) (n : ℕ) (f : A → ℂ) :
    complexBoxUniformity B (n+1) f ^ (2^(n+1) : ℕ) ≤
      C ^ (2^(n+1) : ℕ) * gowersPower n (extendZero B ρ f) := by
  have he := complexCubeSum_dense hB hC hd n
  have hb : (0:ℝ) < (cubesIn B (n+1)).card := by
    have h : 0 < C ^ (2^(n+1) : ℕ) * ((cubesIn B (n+1)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) he
    exact pos_of_mul_pos_right h (by positivity)
  rw [complexBoxUniformity_pow hB,complexPower_extendZero hB,← mul_div_assoc,
    div_le_div_iff₀ hb (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (complexCubeSum_nonneg hB n f)).trans_eq (by ring)

end SarnakK
