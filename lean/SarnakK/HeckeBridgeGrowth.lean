module

public import SarnakK.HeckeBridgeCells
public import SarnakK.HeckeBridgePeriod
public import SarnakK.DyadicDisjoint

/-!
# The joint period and reciprocal mass on an interval of exponents

Logarithmic prime asymptotics serve twice. They give the upper bound
for the CRT period directly, and the lower bound for the mass after
division by the largest possible norm in a box.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "dK" => Module.finrank ℚ K

theorem BallSupply.different {i j : ℕ} (h : i ≠ j) :
    ∀ p ∈ A.T (2^i), ∀ q ∈ A.T (2^j), Ideal.span {q} ≠ Ideal.span {p} := by
  intro p hp q hq he
  exact h (dyadic_ideal_unique A.T A.inj A.bounds i j p hp q hq he.symm).1

theorem BallSupply.log_space (n : ℕ)
    [∀ p, Fintype (𝓞 K ⧸ principalRow (A.T n) p)] :
    Real.log (Fintype.card (BandSpace (A.T n))) =
      ∑ p ∈ A.T n, Real.log (Ideal.absNorm (Ideal.span {p}) : ℝ) := by
  unfold BandSpace
  rw [Fintype.card_pi,Nat.cast_prod,Real.log_prod]
  · rw [← Finset.sum_coe_sort (A.T n)]
    exact Finset.sum_congr rfl fun i _ => by rw [ideal_quotient_card,principalRow]
  intro p _
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

theorem BallSupply.log_period {i j : ℕ} (h : i ≠ j) :
    Real.log (Ideal.absNorm (bandPeriod (A.T (2^i)) (A.T (2^j))) : ℝ) =
      (∑ p ∈ A.T (2^i), Real.log (Ideal.absNorm (Ideal.span {p}) : ℝ)) +
      ∑ q ∈ A.T (2^j), Real.log (Ideal.absNorm (Ideal.span {q}) : ℝ) := by
  let _ := A.single (2^i)
  let _ := A.single (2^j)
  rw [← period_card (fun p hp => (A.bounds _ p hp).1)
    (fun q hq => (A.bounds _ q hq).1) (A.inj _) (A.inj _) (A.different h),
    Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    A.log_space,A.log_space]

theorem BallSupply.period_budget :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ b i j : ℕ,
      N ≤ i → i ≤ b → N ≤ j → j ≤ b → i ≠ j →
      (Ideal.absNorm (bandPeriod (A.T (2^i)) (A.T (2^j))) : ℝ) ≤
        Real.exp (a*((2^b : ℕ) : ℝ)^dK) := by
  obtain ⟨c,hc,ht⟩ := A.count
  have hh : Tendsto (fun i : ℕ => (2:ℕ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hh.eventually
    ((tendsto_order.mp ht).2 (c+1) (by linarith)))
  refine ⟨2*(c+1),by positivity,N,?_⟩
  intro b i j hi hi' hj hj' hij
  have h (k : ℕ) (hk : N ≤ k) (hk' : k ≤ b) :
      (∑ p ∈ A.T (2^k), Real.log (Ideal.absNorm (Ideal.span {p}) : ℝ)) ≤
        (c+1)*((2^b : ℕ) : ℝ)^dK := by
    refine ((div_lt_iff₀ (by positivity : 0 < ((2^k : ℕ) : ℝ)^dK)).mp (hN k hk)).le.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hk')) dK) (by positivity)
  by_cases hp : 0 < (Ideal.absNorm (bandPeriod (A.T (2^i)) (A.T (2^j))) : ℝ)
  · rw [← Real.log_le_iff_le_exp hp,A.log_period hij]
    linarith only [h i hi hi',h j hj hj']
  exact (not_lt.mp hp).trans (Real.exp_pos _).le

theorem BallSupply.mass_budget :
    ∃ a : ℝ, 1 ≤ a ∧ ∃ N : ℕ, ∀ b i : ℕ, N ≤ i → i ≤ b →
      (A.T (2^i)).Nonempty ∧ (realMass (A.T (2^i)))⁻¹ ≤ a * ((b : ℝ) + 1) := by
  obtain ⟨c,hc,ht⟩ := A.dyadic_lower
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  refine ⟨max 1 c⁻¹,le_max_left _ _,N,?_⟩
  intro b i hi hi'
  obtain ⟨hne,hm⟩ := hN i hi
  refine ⟨hne,(inv_anti₀ (by positivity) hm).trans ?_⟩
  rw [inv_div,div_eq_mul_inv,mul_comm]
  exact mul_le_mul (le_max_right _ _) (add_le_add_left (Nat.cast_le.mpr hi') _) (by positivity)
    (le_trans zero_le_one (le_max_left _ _))

end SarnakK.Hecke
