module

public import SarnakK.PrimeModel

/-!
# An elementary polylogarithmic bound for a finite Euler product

For a finite set of primes, squarefree products of different subsets are
distinct. The expansion of the local product at a real exponent above one
therefore sits inside the real zeta series. We approach its pole from the
right at distance 1/log N.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology
open scoped Classical BigOperators

theorem finite_euler_le {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {s : ℝ} (hs : 1 < s) :
    (∏ p ∈ S, (1 + 1 / (p:ℝ)^s)) ≤ ∑' n : ℕ, 1 / (n:ℝ)^s := by
  let d (T : Finset ℕ) := ∏ p ∈ T, p
  have hd {T : Finset ℕ} (hT : T ∈ S.powerset) : (d T).primeFactors = T :=
    Nat.primeFactors_prod fun p hp => hS p (Finset.mem_powerset.mp hT hp)
  have hi : Set.InjOn d S.powerset := fun _ hx _ hy he =>
    (hd hx).symm.trans ((congrArg Nat.primeFactors he).trans (hd hy))
  rw [Finset.prod_one_add]
  refine le_trans ?_ ((Real.summable_one_div_nat_rpow.mpr hs).sum_le_tsum
    (S.powerset.image d) (fun _ _ => by positivity))
  rw [Finset.sum_image hi]
  refine le_of_eq (Finset.sum_congr rfl fun T _ => ?_)
  rw [Finset.prod_div_distrib,Finset.prod_const_one,
    Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  simp [d]

theorem reciprocal_prime_le {p N : ℕ} (hp : Nat.Prime p) (h : p ≤ N) :
    1 + 1 / (p:ℝ) ≤ (1 + 1 / (p:ℝ) ^ (1 + (Real.log (N:ℝ))⁻¹)) ^ 3 := by
  have hN : 1 < (N:ℝ) := by exact_mod_cast hp.one_lt.trans_le h
  have hl := Real.log_pos hN
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hle : (p:ℝ) ^ (Real.log (N:ℝ))⁻¹ ≤ 3 := by
    rw [Real.rpow_def_of_pos hpos,← div_eq_mul_inv]
    exact (Real.exp_le_exp.mpr ((div_le_one hl).mpr
      (Real.log_le_log hpos (by exact_mod_cast h)))).trans Real.exp_one_lt_three.le
  have h₂ : -2 ≤ 1 / (p:ℝ) ^ (1 + (Real.log (N:ℝ))⁻¹) :=
    le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)
  refine le_trans ?_ (one_add_mul_le_pow h₂ 3)
  apply add_le_add le_rfl
  rw [← mul_div_assoc,mul_one,Real.rpow_add hpos,Real.rpow_one]
  rw [div_le_div_iff₀ hpos (by positivity),one_mul,Nat.cast_ofNat,mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left hle hpos.le

theorem finite_euler_log_bound :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ≤ N) →
      (∏ p ∈ S, (1 + 1 / (p:ℝ))) ≤ (2 * Real.log (N:ℝ)) ^ 3 := by
  have hl : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let s (N : ℕ) := 1 + (Real.log (N:ℝ))⁻¹
  have ht : Tendsto s atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [add_zero,s,Pi.inv_apply] using hl.inv_tendsto_atTop.const_add 1
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with N hN
    exact lt_add_of_pos_right _ (inv_pos.mpr hN)
  filter_upwards [(tendsto_sub_mul_tsum_nat_rpow.comp ht).eventually
    (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),hl.eventually (eventually_gt_atTop 0)]
    with N h hN S hS
  have hs : 1 < s N := lt_add_of_pos_right _ (inv_pos.mpr hN)
  have hz : (∑' n : ℕ, 1 / (n:ℝ)^(s N)) ≤ 2 * Real.log (N:ℝ) := by
    change (s N - 1) * _ < 2 at h
    rw [show s N - 1 = (Real.log (N:ℝ))⁻¹ by unfold s; ring,← div_eq_inv_mul] at h
    exact (div_lt_iff₀ hN).mp h |>.le
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun p hp => reciprocal_prime_le (hS p hp).1 (hS p hp).2)) ?_
  rw [Finset.prod_pow]
  exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity)
    ((finite_euler_le (fun p hp => (hS p hp).1) hs).trans hz) _

end SarnakK
