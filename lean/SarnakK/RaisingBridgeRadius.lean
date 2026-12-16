module

public import SarnakK.HeckeBridgeNarrow
public import SarnakK.HeckeBridgeProfiles
public import Mathlib.Topology.Order.Monotone
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Selecting a radius with negligible inner shells

No formula for the density constant in the ball asymptotic is
required. Its monotonicity supplies a point of continuity in every
open interval of admissible radii.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Topology MeasureTheory

def primeLogSum (P : Finset (𝓞 K)) : ℝ := ∑ p ∈ P, Real.log ‖normN p‖

def primeLogLimit (A : BallSupply K) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => primeLogSum (A.T n) / (n : ℝ)^dK) atTop (𝓝 c)

theorem log_limit (A : BallSupply K) : ∃ c : ℝ, 0 < c ∧ primeLogLimit A c := by
  obtain ⟨c,hc,h⟩ := A.count
  refine ⟨c,hc,?_⟩
  simpa only [primeLogLimit,primeLogSum,normN,Complex.norm_natCast,id_eq] using h

theorem log_limit_mono {A B : BallSupply K} {a b : ℝ}
    (ha : primeLogLimit A a) (hb : primeLogLimit B b) (hs : A.r ≤ B.r) : a ≤ b := by
  refine le_of_tendsto_of_tendsto ha hb (Eventually.of_forall fun n => ?_)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Finset.sum_le_sum_of_subset_of_nonneg (B.subball A hs n) fun p hp _ => ?_
  rw [normN,Complex.norm_natCast]
  have h : Ideal.span {p} ≠ (⊥ : Ideal (𝓞 K)) := (B.bounds n p hp).1.ne_zero
  have hp' : 0 < Ideal.absNorm (Ideal.span {p}) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h)
  exact Real.log_nonneg (by exact_mod_cast hp')

theorem interior_continuity {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : MonotoneOn f (Set.Ioo 0 r)) :
    ∃ x ∈ Set.Ioo 0 r, ContinuousAt f x := by
  by_contra! h
  have hnull := hf.countable_not_continuousWithinAt.measure_zero volume
  have hz : volume (Set.Ioo 0 r) = 0 := by
    refine measure_mono_null ?_ hnull
    intro x hx
    exact ⟨hx,fun ht => h x hx (ht.continuousAt (isOpen_Ioo.mem_nhds hx))⟩
  rw [Real.volume_Ioo,sub_zero,ENNReal.ofReal_eq_zero] at hz
  exact hr.not_ge hz

def RegularLogBall (A : BallSupply K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : BallSupply K, H.r < A.r ∧
    ∀ᶠ n : ℕ in atTop, primeLogSum (A.T n \ H.T n) ≤ ε * primeLogSum (A.T n)

set_option maxHeartbeats 900000 in
theorem regular_log_ball (A : BallSupply K) (hm : MitsuiBalls K) :
    ∃ B : BallSupply K, B.r < A.r ∧ RegularLogBall B := by
  have hw (r : ℝ) : ∃ B : BallSupply K, r ∈ Set.Ioo 0 A.r → B.r = r := by
    by_cases hr : r ∈ Set.Ioo 0 A.r
    · obtain ⟨B,hB,_⟩ := A.shrink hm hr.1 hr.2.le
      exact ⟨B,fun _ => hB⟩
    exact ⟨A,fun h => (hr h).elim⟩
  choose B hB using hw
  choose f hf hf' using fun r => log_limit (B r)
  have hmono : MonotoneOn f (Set.Ioo 0 A.r) := by
    intro r hr s hs h
    exact log_limit_mono (hf' r) (hf' s) (by rwa [hB _ hr,hB _ hs])
  obtain ⟨r,hr,hcont⟩ := interior_continuity A.pos hmono
  refine ⟨B r,(hB _ hr).trans_lt hr.2,?_⟩
  intro ε he
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio r))
  have ht : ∀ᶠ s : ℝ in 𝓝[<] r, s ∈ Set.Ioo 0 r ∧ (1-ε)*f r < f s := by
    have hs := mul_lt_of_lt_one_left (hf r) (by linarith : 1-ε < 1)
    filter_upwards [Ioo_mem_nhdsLT hr.1,hlim.eventually (lt_mem_nhds hs)]
      with s h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨s,hs,ht'⟩ := ht.exists
  have hu : (B s).r < (B r).r := by
    rw [hB _ ⟨hs.1,hs.2.trans hr.2⟩,hB _ hr]
    exact hs.2
  refine ⟨B s,hu,?_⟩
  have hl := (hf' r).const_mul (1-ε)
  obtain ⟨v,hv,hv'⟩ := exists_between ht'
  filter_upwards [(tendsto_order.mp hl).2 _ hv,(tendsto_order.mp (hf' s)).1 _ hv',
    eventually_gt_atTop (0:ℕ)] with n h₀ h₀' hn
  have h₁ := h₀.trans h₀'
  change (1-ε)*(primeLogSum ((B r).T n) / (n:ℝ)^dK) <
    primeLogSum ((B s).T n) / (n:ℝ)^dK at h₁
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity)] at h₁
  have hadd : primeLogSum ((B r).T n \ (B s).T n) + primeLogSum ((B s).T n) =
      primeLogSum ((B r).T n) :=
    Finset.sum_sdiff ((B r).subball (B s) hu.le n)
  linarith only [hadd,h₁]

end SarnakK.PrimeTransfer
