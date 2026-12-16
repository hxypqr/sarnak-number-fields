module

public import SarnakK.MixedKKaiTrace

/-!
# Integer budgets for subexponential multiplicative tests
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)

variable {N k : ℕ}

def budget (N : ℕ) (u : ℝ) := ⌈Real.exp (level N u)⌉₊

theorem budget_pos (N : ℕ) (u : ℝ) : 0 < budget N u :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

theorem saving_budget (N : ℕ) (u : ℝ) : 1 ≤ saving N u * (budget N u:ℝ) := by
  rw [saving,Real.exp_neg,inv_mul_eq_div,one_le_div (Real.exp_pos _)]
  exact Nat.le_ceil _

theorem budget_tendsto {u : ℝ} (hu : 0 < u) :
    Tendsto (fun N : ℕ => budget N u) atTop atTop := by
  have ht := Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hu).comp logN_tendsto)
  exact tendsto_nat_ceil_atTop.comp ht

theorem budget_upper (N : ℕ) (hL : 0 ≤ Real.log (N:ℝ)) (u : ℝ) :
    (budget N u:ℝ) ≤ 2 * Real.exp (level N u) := by
  unfold budget
  have h₀ := Real.one_le_exp (show 0 ≤ level N u from Real.rpow_nonneg hL u)
  linarith [Nat.ceil_lt_add_one (Real.exp_pos (level N u)).le]

theorem budget_gap {u v : ℝ} (hu : 0 < u) (huv : u < v) (C : ℝ)
    (hC : 0 ≤ C) (p : ℕ) :
    ∀ᶠ N : ℕ in atTop, C * (budget N u:ℝ)^p ≤ budget N v := by
  filter_upwards [logN_tendsto.eventually (rpow_gap huv ((p:ℝ)+1)),
    logN_tendsto.eventually (eventually_ge_atTop 0),
    ((tendsto_rpow_atTop hu).comp logN_tendsto).eventually
      (eventually_ge_atTop (Real.log (C*2^p)))] with N hg hl hC'
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (budget_upper N hl u) p) hC).trans ?_
  rw [mul_pow,← mul_assoc,← Real.exp_nat_mul]
  have hh : C * 2^p ≤ Real.exp (level N u) :=
    (Real.le_exp_log _).trans (Real.exp_le_exp.mpr hC')
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine (Real.exp_le_exp.mpr ?_).trans (Nat.le_ceil _)
  unfold level
  linarith

theorem budget_power {u α : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hα : 0 < α) (C : ℝ) (hC : 0 ≤ C) (p : ℕ) :
    ∀ᶠ N : ℕ in atTop, C * (budget N u:ℝ)^p ≤ (N:ℝ)^α := by
  obtain ⟨v,huv,hv⟩ := exists_between hu'
  filter_upwards [budget_gap hu huv C hC p,saving_growing hv hα 2,
    logN_tendsto.eventually (eventually_ge_atTop 0)] with N h hg hl
  refine h.trans ((budget_upper N hl v).trans ?_)
  rw [saving,Real.exp_neg,inv_mul_eq_div] at hg
  exact (le_div_iff₀ (Real.exp_pos _)).mp hg

theorem inverse_budget {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (C : ℝ) (hC : 0 ≤ C) (p : ℕ) :
    ∀ᶠ N : ℕ in atTop, C ≤ (budget N v:ℝ) * saving N u ^ p := by
  filter_upwards [budget_gap hu huv C hC p] with N h
  have hs := saving_pos N u
  refine (le_mul_of_one_le_right hC
    (one_le_pow₀ (show 1 ≤ (budget N u:ℝ)*saving N u by
      rw [mul_comm]
      exact saving_budget N u) (n:=p))).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hs.le _)

end SarnakK.PrimeClasses.Kai.Vaughan
