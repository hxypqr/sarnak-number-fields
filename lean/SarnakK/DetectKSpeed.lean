module

public import SarnakK.DetectKLength

/-!
# Polynomial speed control of the generator flows

Interpolate each line using the first s+1 nonnegative integral powers.
The local estimate extends to the whole real line by subdivision in
the right-invariant metric.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Lifting PowerPath Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M r : ℕ}

def interpLimit (s : ℕ) := ⌈(integer_modulus s).choose⌉₊

def rayPrice (s r : ℕ) := interpLimit s + lawExponent s r * sampleCost s

def chartPrice (s r : ℕ) := r + rayPrice s r

theorem chartPrice_tower {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => chartPrice s (u n)) := by
  have h : TowerBound (fun n => lawExponent s (u n)) :=
    (((TowerBound.const s).mul (hu.add hu)).add (TowerBound.const 2)).add (TowerBound.const s)
  exact hu.add ((TowerBound.const (interpLimit s)).add (h.mul (TowerBound.const (sampleCost s))))

theorem exp_dom {M : ℕ} (hm : 2 ≤ M) (n : ℕ) : n ≤ M^n :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm n)

namespace CentralData

variable (A : X.CentralData s M)

include A in
theorem gen_growth (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M)
    (i : X.I) (n : ℕ) :
    ‖X.coord ((X.generator i)^n)‖ ≤ ((M:ℝ)^lawExponent s r)^growth s n := by
  have h₁ : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have h₂ := one_le_pow₀ h₁ (n := lawExponent s r)
  induction n with
  | zero => rw [pow_zero,A.law.zero,norm_zero,growth,pow_zero]; exact zero_le_one
  | succ n ih =>
    have hR := one_le_pow₀ h₂ (n := growth s n)
    have hg : ‖X.coord (X.generator i)‖ ≤ 1 := by
      rw [X.gen_coord]
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j
      rw [Pi.single_apply]
      split <;> simp
    rw [pow_succ]
    refine (A.law.product hr hR ih (hg.trans hR)).trans ?_
    rw [growth,pow_add,pow_mul]
    have h₃ : (lawCost r s M:ℝ) ≤ (M:ℝ)^lawExponent s r :=
      by exact_mod_cast (law_cost_le_power (r := r) (s := s) hm)
    exact mul_le_mul_of_nonneg_right (h₃.trans (le_self_pow₀ h₂ (by decide))) (by positivity)

theorem ray_small (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M) (i : X.I) (t : ℝ)
    (ht : |t| ≤ 1) : ‖X.coord (A.ray i t)‖ ≤ (M:ℝ)^rayPrice s r * |t| := by
  have h₁ : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have h₂ := one_le_pow₀ h₁ (n := lawExponent s r)
  let B := ((M:ℝ)^lawExponent s r)^sampleCost s
  have hc : (integer_modulus s).choose ≤ (M:ℝ)^interpLimit s := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast exp_dom hm (interpLimit s)
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (M:ℝ)^rayPrice s r * |t|)).mpr
  intro j
  have hb (n : ℕ) (hn : n ≤ s) : |(A.powerPoly (X.generator i) j).eval (n:ℝ)| ≤ B := by
    rw [← A.flow_coord,A.flow_nat,← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ j).trans ((A.gen_growth hr hm i n).trans
      (pow_le_pow_right₀ h₂ (Finset.le_sup (f := growth s) (Finset.mem_range.mpr (by omega)))))
  have h := (integer_modulus s).choose_spec.2 _ ((A.power_degree _ _).trans (A.bound j))
    B (by unfold B; positivity) hb t ht
  rw [← A.flow_coord,← A.flow_coord,A.flow_zero,A.law.zero,Pi.zero_apply,sub_zero] at h
  rw [ray,Real.norm_eq_abs,rayPrice,pow_add,pow_mul]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (by unfold B; positivity : 0 ≤ B)) (abs_nonneg _))

theorem ray_metric (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M) (i : X.I) (t : ℝ) :
    X.coordGauge.δ (A.ray i t) 1 ≤ (M:ℝ)^rayPrice s r * |t| := by
  let n := ⌈|t|⌉₊ + 1
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos _)
  have ht : |t/n| ≤ 1 := by
    rw [abs_div,abs_of_pos hn]
    exact div_le_one_of_le₀ ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))) hn.le
  have he (k : ℕ) : (A.ray i (t/n))^k = A.ray i (k*(t/n)) := by
    induction k with
    | zero => rw [pow_zero,Nat.cast_zero,zero_mul,ray,A.flow_zero]
    | succ k ih =>
      rw [pow_succ,ih,Nat.cast_succ k,add_mul,one_mul]
      exact (A.flow_add _ _ _).symm
  have hh := he n
  rw [mul_div_cancel₀ _ hn.ne'] at hh
  rw [← hh]
  refine (X.gauge_power _ _).trans ?_
  have ha : X.coordGauge.δ (A.ray i (t/n)) 1 ≤ (M:ℝ)^rayPrice s r * |t/n| := by
    refine (X.coordGauge.delta_le _ _).trans ?_
    rw [inv_one,mul_one]
    exact A.ray_small hr hm i _ ht
  refine (mul_le_mul_of_nonneg_left ha hn.le).trans_eq ?_
  rw [abs_div,abs_of_pos hn,mul_left_comm,mul_div_cancel₀ _ hn.ne']

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
