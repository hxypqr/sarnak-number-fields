module

public import SarnakK.MixedKKaiConvex

/-!
# The Gowers estimate on full boxes alone

No convex or congruence restriction is imposed on the prime error.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


/-- The unweighted full-box specialization of the estimate of Kai,
arXiv:2306.16983, Corollary 9.2, with strictly bounded prime cutoff `q+1`. -/
def FullSaving (b : Coordinates K) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ A : ℕ, 2 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, Real.exp (Real.log (N:ℝ) ^ (1/100:ℝ)) < (q:ℝ)+1 →
      (q:ℝ)+1 < Real.exp (Real.log (N:ℝ) ^ (1/3:ℝ)) →
      boxUniformity (centredBox b N) r (fun x => principalMangoldt x - primeModel K q x) ≤
        C / Real.log (N:ℝ)^A

def remainder (N : ℕ) (x : 𝓞 K) := principalMangoldt x - primeModel K (cutoff N) x

theorem ambient_size (b : Coordinates K) {c : ℕ} (hc : 0 < c)
    (Q : ℕ → ℕ) (hQ : ∀ᶠ N : ℕ in atTop, Q N ≤ N) :
    ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ x ∈ centredBox b (↑(c*N):ℝ),
      |principalMangoldt x - primeModel K (Q N) x| ≤ Real.log (N:ℝ)^k := by
  obtain ⟨k,hk⟩ := primeModel_polylog K
  have ht : Tendsto (fun N : ℕ => c*N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hc) tendsto_id
  refine ⟨max 4 k + 1,?_⟩
  filter_upwards [ht.eventually (principal_polylog b),hk,hQ,
    logN_tendsto.eventually (eventually_ge_atTop 2),
    logN_tendsto.eventually (eventually_ge_atTop (Real.log c)),eventually_gt_atTop 0]
    with N h h₁ h₂ hL hC hN x hx
  have hl : 1 ≤ Real.log (N:ℝ) := le_trans (by norm_num : (1:ℝ) ≤ 2) hL
  have hs : Real.log (↑(c*N):ℝ) ≤ Real.log (N:ℝ)^2 := by
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    change _ ≤ Real.log (N:ℝ) at hC hL
    nlinarith
  have h₀ : 0 ≤ Real.log (↑(c*N):ℝ) := Real.log_nonneg (by exact_mod_cast Nat.mul_pos hc hN)
  have he := (h x hx).trans (pow_le_pow_left₀ h₀ hs 2)
  rw [← pow_mul] at he
  let U := Real.log (N:ℝ)^max 4 k
  have hu : 0 ≤ U := zero_le_one.trans (one_le_pow₀ hl)
  refine (abs_sub ..).trans ((add_le_add (he.trans (pow_le_pow_right₀ hl (le_max_left 4 k)))
    ((h₁ _ h₂ x).trans (pow_le_pow_right₀ hl (le_max_right 4 k)))).trans ?_)
  rw [pow_succ,← mul_two]
  exact mul_le_mul_of_nonneg_left hL hu

theorem remainder_size (b : Coordinates K) {c : ℕ} (hc : 0 < c) :
    ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ x ∈ centredBox b (↑(c*N):ℝ),
      |remainder N x| ≤ Real.log (N:ℝ)^k :=
  ambient_size b hc cutoff cutoff_le

theorem FullSaving.ambient {b : Coordinates K} (h : FullSaving b)
    {r c : ℕ} (hr : 1 ≤ r) (hc : 0 < c) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, boxUniformity (centredBox b (↑(c*N):ℝ)) r (remainder N) ≤
      (Real.log (N:ℝ)^A)⁻¹ := by
  obtain ⟨C,hC,hU⟩ := h r hr (A+2) (by omega)
  have ht : Tendsto (fun N : ℕ => c*N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hc) tendsto_id
  filter_upwards [ht.eventually hU,scaled_range hc,eventually_gt_atTop 0,
    logN_tendsto.eventually (eventually_ge_atTop C),
    logN_tendsto.eventually (eventually_ge_atTop 1)] with N h' hq hN h₁ h₂
  have hL : Real.log (N:ℝ) ≤ Real.log (↑(c*N):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left N hc)
  have hl := zero_lt_one.trans_le h₂
  refine (h' (cutoff N) hq.1 hq.2).trans ((div_le_div_of_nonneg_left hC.le
    (pow_pos hl _) (pow_le_pow_left₀ hl.le hL _)).trans ?_)
  rw [pow_add,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (h₁.trans (le_self_pow₀ h₂ (by decide))) (pow_nonneg hl.le _)

end SarnakK.PrimeClasses.Kai
