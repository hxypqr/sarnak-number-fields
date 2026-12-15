module

public import SarnakK.IntegralForms
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Interpolation on a translated lattice progression

An order d difference extracts the top form with its integer factorial.
The bound on the coefficient is independent of the starting point.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Forms
open Polynomial

variable {R : Type} [CommRing R] {d : ℕ} {f : R → ℝ}

/-- Restricting to a line preserves the upper degree bound. The top
coefficient is the value of the homogeneous form on the direction. -/
theorem line_polynomial (hf : Integral d f) (z x : R) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ P.coeff d = f x ∧
      ∀ n : ℕ, P.eval (n : ℝ) = f (z + n • x) := by
  induction hf with
  | const c => exact ⟨C (c : ℝ), by simp, by simp, fun n => by simp⟩
  | linear u =>
    refine ⟨C (u x : ℝ) * X + C (u z : ℝ), natDegree_linear_le, ?_, ?_⟩
    · rw [coeff_add, coeff_C]
      simp
    · intro n
      simp only [eval_add, eval_mul, eval_C, eval_X, map_add, map_nsmul]
      simp only [nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      ring
  | plus _ _ ih ig =>
    obtain ⟨P,hP,he,hf⟩ := ih
    obtain ⟨Q,hQ,he',hg⟩ := ig
    exact ⟨P + Q, natDegree_add_le_of_degree_le hP hQ, by simp only [coeff_add,he,he'],
      fun n => by simp only [eval_add,hf,hg]⟩
  | times _ _ ih ig =>
    obtain ⟨P,hP,he,hf⟩ := ih
    obtain ⟨Q,hQ,he',hg⟩ := ig
    exact ⟨P * Q, natDegree_mul_le.trans (Nat.add_le_add hP hQ),
      by simp only [coeff_mul_add_eq_of_natDegree_le hP hQ,he,he'],
      fun n => by simp only [eval_mul,hf,hg]⟩

theorem difference_bound (g : ℝ → ℝ) (d : ℕ) (z H : ℝ)
    (h : ∀ n : ℕ, n ≤ d → |g (z + n)| ≤ H) :
    |(fwdDiff (1 : ℝ))^[d] g z| ≤ 2 ^ d * H := by
  induction d generalizing z with
  | zero => simpa using h 0 le_rfl
  | succ d ih =>
    have h₁ := ih z (fun n hn => h n (Nat.le_succ_of_le hn))
    have h₂ := ih (z+1) (fun n hn => by
      rw [show z + 1 + n = z + ((n+1 : ℕ) : ℝ) by push_cast; ring]
      exact h (n+1) (Nat.succ_le_succ hn))
    rw [Function.iterate_succ_apply', fwdDiff, pow_succ]
    exact (abs_sub _ _).trans (by linarith only [h₁,h₂])

theorem top_bound (P : Polynomial ℝ) (hdeg : P.natDegree ≤ d)
    {H : ℝ} (h : ∀ n : ℕ, n ≤ d → |P.eval (n : ℝ)| ≤ H) :
    |P.coeff d * (d.factorial : ℝ)| ≤ 2 ^ d * H := by
  have hb := difference_bound P.eval d 0 H (fun n hn => by simpa only [zero_add] using h n hn)
  rcases lt_or_eq_of_le hdeg with hl | he
  · rw [coeff_eq_zero_of_natDegree_lt hl, zero_mul, abs_zero]
    exact (abs_nonneg _).trans hb
  · subst d
    rw [Polynomial.fwdDiff_iter_degree_eq_factorial] at hb
    simpa only [Pi.smul_apply, Pi.natCast_apply, smul_eq_mul, leadingCoeff] using hb

theorem progression_bound (hf : Integral d f) (z x : R) {H : ℝ} (k : ℕ)
    (h : ∀ n : ℕ, n ≤ d → |f (z + n • ((k : R) * x))| ≤ H) :
    |(k : ℝ) ^ d * f x * (d.factorial : ℝ)| ≤ 2 ^ d * H := by
  obtain ⟨P,hP,hc,he⟩ := line_polynomial hf z ((k : R) * x)
  rw [← homogeneous_of_integral hf k x, ← hc]
  refine top_bound P hP ?_
  intro n hn
  rw [he]
  exact h n hn

end SarnakK.Forms
