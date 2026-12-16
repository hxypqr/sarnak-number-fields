module

public import SarnakK.HeckeBridgeCells

/-!
# Reciprocal masses of the two neighbouring dyadic bands

The logarithmic prime count on a fixed ball gives the matching upper
bound on its reciprocal mass. Shifting the dyadic index by at most
half of that index therefore changes this mass by a bounded factor.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "dK" => Module.finrank ℚ K

theorem BallSupply.dyadic_log_floor (i : ℕ) (hi : 3 ≤ i)
    (p : 𝓞 K) (hp : p ∈ A.T (2^i)) :
    ((i : ℝ)+1) * (Real.log 2 / 2) ≤ Real.log ‖normN p‖ := by
  let n := (2 : ℕ)^i
  have hn : 1 ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n from one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)))
  have hpow : (n : ℝ) ≤ (n : ℝ)^dK := by
    simpa only [pow_one] using pow_le_pow_right₀ hn (show 1 ≤ dK from Module.finrank_pos)
  have hmin : (n : ℝ)/2 ≤ ‖normN p‖ := by
    rw [normN,Complex.norm_natCast]
    refine le_trans ?_ (A.bounds n p hp).2.1
    linarith only [hn,hpow]
  have hn' := zero_lt_one.trans_le hn
  refine le_trans ?_ (Real.log_le_log (half_pos hn') hmin)
  rw [Real.log_div hn'.ne' (by norm_num)]
  unfold n
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have h3 : (3 : ℝ) ≤ i := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_right h3 (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le]

theorem BallSupply.dyadic_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop,
      realMass (A.T (2^i)) ≤ C / ((i : ℝ)+1) := by
  obtain ⟨a,ha,ht⟩ := A.count
  have hh : Tendsto (fun i : ℕ => (2:ℕ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨(a+1) * (4/3) / (Real.log 2 / 2),by positivity,?_⟩
  filter_upwards [hh.eventually ((tendsto_order.mp ht).2 (a+1) (by linarith)),
    eventually_ge_atTop (3 : ℕ)] with i hcount hi
  let n := (2 : ℕ)^i
  let M := 3/4 * (n : ℝ)^dK
  have hn : 0 < n := by unfold n; positivity
  have hm : 0 < M := by unfold M; positivity
  let t := ((i : ℝ)+1) * (Real.log 2 / 2)
  have ht' : 0 < t := by unfold t; positivity
  have hsum : ∑ p ∈ A.T n, Real.log ‖normN p‖ ≤ (a+1) * (n : ℝ)^dK := by
    simp only [normN,Complex.norm_natCast]
    exact ((div_lt_iff₀ (by positivity : 0 < (n : ℝ)^dK)).mp hcount).le
  have h : realMass (A.T n) * t ≤ (a+1)*(4/3) := by
    calc
      _ ≤ ∑ p ∈ A.T n, Real.log ‖normN p‖ / M := by
        rw [realMass,Finset.sum_mul]
        refine Finset.sum_le_sum fun p hp => ?_
        have hN : M ≤ ‖normN p‖ := by
          rw [normN,Complex.norm_natCast]
          exact (A.bounds n p hp).2.1
        rw [div_mul_eq_mul_div,one_mul]
        exact (div_le_div_of_nonneg_left ht'.le hm hN).trans
          (div_le_div_of_nonneg_right (A.dyadic_log_floor i hi p hp) hm.le)
      _ ≤ (a+1) * (n : ℝ)^dK / M := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right hsum hm.le
      _ = _ := by unfold M; field_simp <;> ring
  rw [le_div_iff₀ (by positivity : 0 < (i : ℝ)+1),
    le_div_iff₀ (by positivity : 0 < Real.log 2 / 2),mul_assoc]
  exact h

theorem BallSupply.shifted_masses :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ ℓ : ℕ, 2*ℓ ≤ k →
      ∀ j ∈ ({k,k-ℓ} : Finset ℕ), (A.T (2^j)).Nonempty ∧
        c / ((k : ℝ) + 1) ≤ realMass (A.T (2^j)) ∧
        realMass (A.T (2^j)) ≤ C / ((k : ℝ) + 1) ∧ realMass (A.T (2^j)) ≤ 1 := by
  obtain ⟨c,hc,hl⟩ := A.dyadic_lower
  obtain ⟨C,hC,hu⟩ := A.dyadic_upper
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.and hu)
  refine ⟨c,2*C,hc,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*N),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*C))]
    with k hk hCk
  intro ℓ hℓ j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  obtain ⟨⟨hne,hl'⟩,hu'⟩ := hN j (by omega)
  have h₁ : (j : ℝ)+1 ≤ (k : ℝ)+1 := by exact_mod_cast (show j+1 ≤ k+1 by omega)
  have h₂ : (k : ℝ)+1 ≤ 2*((j : ℝ)+1) := by exact_mod_cast (show k+1 ≤ 2*(j+1) by omega)
  have h₃ : realMass (A.T (2^j)) ≤ 2*C / ((k : ℝ)+1) := by
    calc
      realMass (A.T (2^j)) ≤ C / ((j : ℝ)+1) := hu'
      _ ≤ 2*C / ((k : ℝ)+1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact (mul_le_mul_of_nonneg_left h₂ hC.le).trans_eq (by ring)
  refine ⟨hne,(div_le_div_of_nonneg_left hc.le (by positivity) h₁).trans hl',h₃,h₃.trans ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < (k : ℝ)+1)]
  linarith only [hCk]

end SarnakK.Hecke
