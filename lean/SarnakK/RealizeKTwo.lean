module

public import SarnakK.RealizeKCyclic
public import SarnakK.RealizeKPhase

/-!
# An unconditional quantitative filtered inverse theorem at order two

The cyclic Fourier argument gives a one-dimensional progression.
The complexity envelope is uniform over all positive lengths.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse
open scoped Classical BigOperators ComplexConjugate

variable {N z C s : ℕ} {f : ℤ → ℝ}

theorem budget_power (p z : ℕ) : (4*z)^p ≤ budget (p+1) z := by
  have h₁ : 4*z ≤ 2^(z+2) := by
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_right 4 (Nat.lt_two_pow_self.le)
  have h₂ : p ≤ (z+2)^p :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) p)
  refine (Nat.pow_le_pow_left h₁ p).trans ?_
  rw [← pow_mul,budget,pow_succ']
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h₂)

theorem budget_eight (C : ℕ) (hz : 0 < z) : 8 ≤ budget (C+1) z := by
  exact Nat.pow_le_pow_right (n := 2) (by decide) (show 3 ≤ (z+2)^(C+1) from
    (show 3 ≤ z+2 by omega).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))

theorem gowers_to_phase (hN : 0 < N) (hz : 0 < z)
    (hf : ∀ n ∈ positiveInterval N, |f n| ≤ 1)
    (hu : (z:ℝ)⁻¹ / 2 ≤ boxUniformity (positiveInterval N) 2 f) :
    ∃ v : Malcev.Space 1, ((4*z:ℝ)⁻¹)^2 ≤
      ‖𝔼 n ∈ positiveInterval N, (f n:ℂ) * Torus.test (Torus.linear v n)‖ := by
  let : NeZero N := ⟨hN.ne'⟩
  have ht := cyclic_lower (k := 1) hz hu
  obtain ⟨χ,hχ⟩ := gowers_two_inverse (cyclic_bound hf) ht
  obtain ⟨v,hv⟩ := Torus.cyclic_phase χ
  refine ⟨v,?_⟩
  simp only [hv]
  rw [cyclic_coefficient,norm_div,Complex.norm_ofNat] at hχ
  exact hχ.trans (div_le_self (norm_nonneg _) (by norm_num))

theorem filtered_two : FilteredAt 2 1 3 := by
  intro z hz
  have hD : 8 ≤ budget 3 z := budget_eight 2 hz
  refine ⟨by omega,?_⟩
  intro N hN f hf hu
  obtain ⟨v,hv⟩ := gowers_to_phase (by omega) hz hf hu
  have hD' : 2 ≤ budget 3 z := by omega
  refine ⟨1,by omega,Torus.table 1 Nat.one_pos hD',Torus.test,Torus.phase_test Nat.one_pos hD,
    Torus.linear v,Torus.adapted v Nat.one_pos hD',?_⟩
  refine le_trans ?_ hv
  rw [inv_pow,← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast budget_power 2 z)

end SarnakK.Hecke.CoordinateInverse
