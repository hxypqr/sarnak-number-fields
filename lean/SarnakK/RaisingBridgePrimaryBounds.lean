module

public import SarnakK.RaisingBridgePeriodSize
public import SarnakK.HeckeBridgeLog

/-!
# Uniform mass and size bounds on the primary alphabet
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Ordered

variable {P : Finset (𝓞 K)} {A : BallSupply K} {a b B J i u H : ℕ} {X : ℝ}

theorem primary_bounds (A : BallSupply K) :
    ∀ᶠ i : ℕ in atTop, ∀ P ⊆ A.T (2^i), realMass P ≤ 1 ∧
      (P.card:ℝ) ≤ 2*((2^i : ℕ):ℝ)^dK := by
  obtain ⟨C,hC,h⟩ := A.dyadic_upper
  filter_upwards [h,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop C)] with i hi hi'
  intro P hp
  have hm : realMass P ≤ 1 := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg hp
      (fun p _ _ => by positivity : ∀ p ∈ A.T (2^i), p ∉ P → 0 ≤ 1 / ‖normN p‖)).trans
      (hi.trans ((div_le_one (by positivity)).mpr (by linarith)))
  refine ⟨hm,?_⟩
  let M := 2*((2^i : ℕ):ℝ)^dK
  have hM : 0 < M := by unfold M; positivity
  have ht : (P.card:ℝ)/M ≤ realMass P := by
    rw [← mul_one (P.card:ℝ),mul_div_assoc,← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun p h' => ?_
    rw [normN,Complex.norm_natCast]
    have hn : 0 < ((2^i : ℕ):ℝ)^dK := by positivity
    obtain ⟨hl,hu⟩ := (A.bounds _ p (hp h')).2
    unfold M
    exact div_le_div_of_nonneg_left zero_le_one (by linarith only [hl,hn]) (by linarith only [hu,hn])
  exact (div_le_one hM).mp (ht.trans hm)

theorem MarkedWindow.primary_index {n : ℕ} (hw : MarkedWindow a b B J i u H X)
    (ha : 0 < a) (hn : ((2^(2^(a*n+1) : ℕ) : ℕ) : ℝ) ≤ X) : n ≤ i := by
  have ht : (2^(a*n) : ℝ) ≤ Real.log X := by
    refine le_trans ?_ (Real.log_le_log (by positivity) hn)
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    exact le_trans (le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ)^(a*n))
      (by linarith only [Real.log_two_gt_d9] : 1 ≤ 2*Real.log 2)) (le_of_eq (by ring))
  have hk := ht.trans hw.small_lower
  rw [← pow_mul,mul_comm i] at hk
  exact Nat.le_of_mul_le_mul_left ((pow_le_pow_iff_right₀ (by norm_num : 1 < (2:ℝ))).mp hk) ha

theorem MarkedWindow.log_bound (hw : MarkedWindow a b B J i u H X)
    (hx : 1 < Real.log X) : Real.log (Real.log X) ≤ a*((i:ℝ)+1) := by
  refine (Real.log_le_log (zero_lt_one.trans hx) hw.small_lower).trans ?_
  rw [Real.log_pow,Real.log_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hl : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hl).trans (le_add_of_nonneg_right zero_le_one)

theorem MarkedWindow.primary_mass (hw : MarkedWindow a b B J i u H X)
    (hx : 1 < Real.log X) (hp : P ⊆ A.T (2^i))
    (hm : 1 ≤ (Real.log (Real.log X))^5 * realMass P) :
    P.Nonempty ∧ (realMass P)⁻¹ ≤ (a*((i:ℝ)+1))^5 := by
  have hn : P.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h,realMass] at hm
    exact zero_lt_one.not_ge hm
  have hp' := realMass_pos hn (primary_prime hp)
  refine ⟨hn,?_⟩
  rw [← one_div,div_le_iff₀ hp']
  exact hm.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.log_pos hx).le (hw.log_bound hx) 5) hp'.le)

end SarnakK.PrimeTransfer
