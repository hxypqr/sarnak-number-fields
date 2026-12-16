module

public import SarnakK.KaiKTypePacking
public import SarnakK.KaiKDivisorMoments
public import SarnakK.MixedKKaiTerms

/-!
# Divisor moments of principal ideals in a box

An ideal of norm n occurs at most O(N^d/n) times. The reciprocal
ideal moment controls the sum over all generators, including units.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "IdlK" => Ideal (𝓞 K)
local notation "dK" => Module.finrank ℚ K

theorem principal_moment_sum (B : Finset (𝓞 K)) (X m : ℕ) (hm : 0 < m) {C : ℝ}
    (hb : ∀ x ∈ B, (Ideal.span {x}).absNorm ≤ X)
    (hp : ∀ I : IdlK, I ≠ 0 →
      ((B.filter (fun x => x ≠ 0 ∧ I ∣ Ideal.span {x})).card : ℝ) ≤ C / I.absNorm) :
    (∑ x ∈ B, tauPow m (Ideal.span {x})) ≤
      C * ∑ I ∈ window K X, tauPow m I / I.absNorm := by
  have h (x) (hx : x ∈ B) : tauPow m (Ideal.span {x}) ≤
      ∑ I ∈ window K X, if x ≠ 0 ∧ I ∣ Ideal.span {x} then tauPow m I else 0 := by
    by_cases hz : x = 0
    · rw [hz,tauPow,divisors,Ideal.span_singleton_eq_bot.mpr rfl,
        Ideal.absNorm_eq_zero_iff.mpr rfl,window_zero,Finset.filter_empty,
        Finset.card_empty,Nat.cast_zero,zero_pow hm.ne']
      exact Finset.sum_nonneg fun I _ => ite_nonneg (tauPow_nonneg m I) le_rfl
    have hn : Ideal.span {x} ≠ 0 := by
      rw [Ne,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]
      exact hz
    rw [← Finset.sum_filter]
    exact Finset.single_le_sum (f:=tauPow m) (fun I _ => tauPow_nonneg m I)
      (Finset.mem_filter.mpr ⟨mem_window.mpr ⟨hn,hb x hx⟩,hz,dvd_refl _⟩)
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun I hi => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hp I (mem_window.mp hi).1)
    (tauPow_nonneg m I)).trans_eq (by ring)

theorem element_moments (e : Coordinates K) (m : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ N : ℕ in atTop,
      (∑ x ∈ centredBox e N, ((divisors (Ideal.span {x})).card:ℝ)^m) ≤
        c * (N:ℝ)^dK * (Real.log (N:ℝ))^(2^m) := by
  by_cases hm : m = 0
  · subst m
    refine ⟨(3:ℝ)^dK,one_le_pow₀ (by norm_num),?_⟩
    filter_upwards [eventually_gt_atTop 0,logN_tendsto.eventually (eventually_ge_atTop 1)]
      with N hN hL
    simp only [pow_zero,Finset.sum_const,nsmul_eq_mul,mul_one,centredBox_card,
      Nat.floor_natCast]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
    rw [← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left (by omega : 2*N+1 ≤ 3*N) dK
  obtain ⟨C,hC,h⟩ := typeI_packing e
  obtain ⟨c,hc,h'⟩ := divisor_moments K m
  have hc' := zero_lt_one.trans_le hc
  let D := C*c*((dK:ℝ)+2)^(2^m)
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  filter_upwards [h,ceiling_bound e,eventually_gt_atTop 0,
    logN_tendsto.eventually (eventually_ge_atTop 1)] with N hp hcap hN hL
  change 1 ≤ Real.log (N:ℝ) at hL
  have hl := zero_lt_one.trans_le hL
  have hx : 1 ≤ ceilingNorm K N := Nat.one_le_pow _ _ hN
  have hw := (h' _ hx).2
  have hu : 1+Real.log (ceilingNorm K N:ℝ) ≤ ((dK:ℝ)+2)*Real.log N := by
    rw [ceilingNorm,Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]
    linarith
  have hv : 0 ≤ 1+Real.log (ceilingNorm K N:ℝ) := add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast hx))
  refine (principal_moment_sum _ _ m (Nat.pos_of_ne_zero hm) hcap hp).trans ?_
  refine (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hv hu _) hc'.le)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 D) (by positivity)) (by positivity))
  unfold D
  rw [mul_pow _ (Real.log _)]
  exact le_of_eq (by ring)

end SarnakK.PrimeClasses.Kai.Vaughan
