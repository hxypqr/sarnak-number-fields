module

public import SarnakK.PlaneKSandersAverage

/-!
# Croot–Sisask sampling by a two-sided exponential moment

A single tuple controls all translates of every dense uniform measure.
The proof uses a restriction estimate on its exponential moment, so
no union bound over translates enters the sample size.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ} {r t : ℝ}

variable [Nonempty X]

def deviation (f : X → ℝ) (a : Fin n → X) : ℝ := ∑ i, (f (a i) - 𝔼 y, f y)

theorem deviation_exp {f : X → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (ht : |t| ≤ 1) (n : ℕ) :
    (𝔼 a : Fin n → X, exp (t * deviation f a)) ≤ exp (n*t^2) := by
  simp only [deviation,Finset.mul_sum,Real.exp_sum,exp_nat_mul]
  rw [mean_product (fun x => exp (t*(f x - 𝔼 y, f y)))]
  exact pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ => (exp_pos _).le) (exp_centered hf ht) _

theorem deviation_abs_exp {f : X → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (ht : |t| ≤ 1) (n : ℕ) :
    (𝔼 a : Fin n → X, exp (t * |deviation f a|)) ≤ 2 * exp (n*t^2) := by
  have hh (u : ℝ) : exp (t*|u|) ≤ exp (t*u) + exp ((-t)*u) := by
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos h,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le
  refine (Finset.expect_le_expect fun a _ => hh (deviation f a)).trans ?_
  rw [Finset.expect_add_distrib,two_mul]
  exact add_le_add (deviation_exp hf ht n) (by
    simpa only [neg_sq] using deviation_exp hf (t := -t) (by rwa [abs_neg]) n)

variable [Nonempty Y]

def sampleCost (t : ℝ) (F : X → Y → ℝ) (a : Fin n → X) : ℝ :=
  𝔼 y, exp (t * |deviation (fun x => F x y) a|)

theorem sample_bound {F : X → Y → ℝ} (hf : ∀ x y, F x y ∈ Set.Icc (0:ℝ) 1)
    (ht : |t| ≤ 1) (n : ℕ) :
    (𝔼 a : Fin n → X, sampleCost t F a) ≤ 2 * exp (n*t^2) := by
  unfold sampleCost
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun y _ => deviation_abs_exp (fun x => hf x y) ht n

omit [Nonempty Y] in
theorem sample_restrict {F : X → Y → ℝ} {a : Fin n → X}
    (ha : sampleCost t F a ≤ 4 * exp (n*t^2))
    (ι : X → Y) (hi : Function.Injective ι)
    (hk : (Fintype.card Y:ℝ) ≤ 2^k * Fintype.card X) :
    t * (𝔼 x, |deviation (fun z => F z (ι x)) a|) ≤ k + 2 + n*t^2 := by
  apply exp_le_exp.mp
  rw [Finset.mul_expect]
  refine (exp_mean _).trans ((mean_embed ι hi hk
    (fun y => exp (t * |deviation (fun z => F z y) a|)) (fun _ => (exp_pos _).le)).trans ?_)
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (2:ℝ)^k)).trans ?_
  rw [← mul_assoc,Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  simpa only [Nat.cast_add,Nat.cast_ofNat,pow_add,show (2:ℝ)^2 = 4 by norm_num]
    using binary_le_exp (k+2)

end SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
