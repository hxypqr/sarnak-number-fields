module

public import SarnakK.KaiKPrimeModel
public import SarnakK.KaiKSieve

/-!
# Logarithmic growth of the exponential term in the finite sieve
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology
open scoped Classical BigOperators

theorem sieve_exp_factor {p C : ℕ} {a : ℝ} (hp : p.Prime) (ha : a ≤ (C:ℝ)/p) :
    Real.exp (2*a) ≤ (1 + 1/(p:ℝ)) ^ (4*C) := by
  have h₁ : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have h₀ : 0 < (p:ℝ) := lt_of_lt_of_le zero_lt_one h₁
  have hlog : 1 / (2*(p:ℝ)) ≤ Real.log (1 + 1/(p:ℝ)) := by
    calc
      _ ≤ 1 / ((p:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = 1 - (1 + 1/(p:ℝ))⁻¹ := by field_simp; ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos (by positivity)
  have hpos : 0 < 1 + 1/(p:ℝ) := by positivity
  apply (Real.le_log_iff_exp_le (pow_pos hpos _)).mp
  rw [Real.log_pow]
  refine (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (4*C)))
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem sieve_exp_polylog (C : ℕ) :
    ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ N) →
      ∀ a : ℕ → ℝ, (∀ p ∈ P, a p ≤ (C:ℝ)/p) →
        Real.exp (2 * ∑ p ∈ P, a p) ≤ Real.log (N:ℝ)^k := by
  refine ⟨3*(4*C)+1,?_⟩
  have hl : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [finite_euler_log_bound,hl.eventually (eventually_ge_atTop (2^(3*(4*C))))]
    with N hN hc P hP a ha
  rw [Finset.mul_sum,Real.exp_sum]
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    (fun p hp => sieve_exp_factor (hP p hp).1 (ha p hp))) ?_
  rw [Finset.prod_pow]
  refine (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) (hN P hP) _).trans ?_
  rw [← pow_mul,mul_pow,pow_succ (Real.log _),mul_comm (Real.log _ ^ _)]
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg (le_trans (by positivity) hc) _)

end SarnakK
