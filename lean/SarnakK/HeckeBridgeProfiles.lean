module

public import SarnakK.HeckeBridgeSize
public import SarnakK.DyadicTransfer

/-!
# Separated exponent intervals for the two large prime families

The norm ceiling only depends on the largest exponent. A single
fixed lower bound on the endpoint ratio supplies both marked families
with reciprocal mass at least one.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "dK" => Module.finrank ℚ K

def normCeiling (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  (5/4 : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ Module.finrank ℚ K

theorem one_le_normCeiling (K : Type) [Field K] [NumberField K] (n : ℕ) :
    1 ≤ normCeiling K n := by
  have h : (1 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ (2:ℕ)^n from one_le_pow₀ (by decide))
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)

theorem BallSupply.le_normCeiling {i n : ℕ} (h : i ≤ n) (p : 𝓞 K) (hp : p ∈ A.T (2^i)) :
    ‖normN p‖ ≤ normCeiling K n := by
  rw [normN, Complex.norm_natCast]
  apply (A.bounds _ p hp).2.2.trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) h)) dK) (by norm_num)

theorem BallSupply.range_ceiling {D t u : ℕ} (h : t ≤ u) (p : 𝓞 K) (hp : p ∈ dyadicRange A.T D t) :
    ‖normN p‖ ≤ normCeiling K (D*u) := by
  obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hp
  exact A.le_normCeiling ((Finset.mem_Ico.mp hi).2.le.trans (Nat.mul_le_mul_left D h)) p hp

theorem BallSupply.subball (H : BallSupply K) (hr : H.r ≤ A.r) (n : ℕ) :
    H.T n ⊆ A.T n := by
  intro p hp
  obtain ⟨hn,hp',h⟩ := (H.full n p).mp hp
  exact (A.full n p).mpr ⟨hn,hp',Metric.mem_ball.mpr ((Metric.mem_ball.mp h).trans_le hr)⟩

theorem BallSupply.before_range {D j t : ℕ} (h : j < t) :
    ∀ p ∈ A.T (2^j), ∀ q ∈ dyadicRange A.T D t, Ideal.span {q} ≠ Ideal.span {p} := by
  intro p hp q hq he
  obtain ⟨i,hi,hq⟩ := Finset.mem_biUnion.mp hq
  have hj := (dyadic_ideal_unique A.T A.inj A.bounds j i p hp q hq he.symm).1
  exact h.not_ge ((Finset.mem_Ico.mp hi).1.trans_eq hj.symm)

theorem BallSupply.large_range_mass {z : ℝ} (hz : 0 < z) :
    ∃ D N : ℕ, 1 < D ∧ ∀ E t, D ≤ E → N ≤ t → z ≤ realMass (dyadicRange A.T E t) := by
  have hp (n : ℕ) (p : 𝓞 K) (h : p ∈ A.T n) :
      Prime (Ideal.span {p}) ∧ ‖normN p‖ ≤ 5/4 * (n : ℝ)^dK := by
    rw [normN,Complex.norm_natCast]
    exact ⟨(A.bounds n p h).1,(A.bounds n p h).2.2⟩
  obtain ⟨D,hD,ht⟩ := A.lower.dyadic_mass_interval (by norm_num : (0 : ℝ) < 5/4) hp hz
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  refine ⟨D,N,hD,?_⟩
  intro E t hE ht
  rw [dyadicRange,dyadic_realMass A.T A.inj A.bounds]
  apply (hN t ht).trans
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => ?_)
  · intro i hi
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,
      (Finset.mem_Ico.mp hi).2.trans_le (Nat.mul_le_mul_right t hE)⟩
  · unfold realMass
    exact Finset.sum_nonneg (fun p _ => by positivity)

theorem BallSupply.range_mass :
    ∃ D N : ℕ, 1 < D ∧ ∀ E t, D ≤ E → N ≤ t → 1 ≤ realMass (dyadicRange A.T E t) :=
  A.large_range_mass zero_lt_one

/-- These predicates involve the two late intervals alone. They are
fixed before the initial length is changed even once. -/
structure BallSupply.LateRanges (D t u : ℕ) : Prop where
  wide : 1 < D
  separated : D*t ≤ u
  left : 1 ≤ realMass (dyadicRange A.T D t)
  right : 1 ≤ realMass (dyadicRange A.T D u)

theorem BallSupply.late_ranges :
    ∃ D₀ N : ℕ, 1 < D₀ ∧ ∀ D t u : ℕ, D₀ ≤ D → N ≤ t → D*t ≤ u → A.LateRanges D t u := by
  obtain ⟨D₀,N,hD₀,h⟩ := A.range_mass
  refine ⟨D₀,N,hD₀,?_⟩
  intro D t u hD ht hu
  have hd := hD₀.trans_le hD
  have htu := (Nat.le_mul_of_pos_left t hd.le).trans hu
  exact ⟨hd,hu,h D t hD ht,h D u hD (ht.trans htu)⟩

theorem BallSupply.full_threshold {e : ℝ} (he : 0 < e) (G : ℝ) :
    ∀ᶠ i : ℕ in atTop, (A.T (2^i)).Nonempty ∧
    (∀ p ∈ A.T (2^i), ∀ q ∈ A.T (2^i), OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p) ∧
    2 * G^2 ≤ e * ((A.T (2^i)).card : ℝ) := by
  obtain ⟨c,hc,h⟩ := A.dyadic_lower
  filter_upwards [h,A.cell_card_threshold hc he G 0] with i hi hcard
  have hcell : A.Cell i A.r c (A.T (2^i)) :=
    ⟨(by exact fun _ h => h),hi.1,hi.2,1,Metric.mem_ball_self A.pos,
      fun p hp => Metric.mem_ball.mp ((A.full _ p).mp hp).2.2⟩
  have h' := hcard _ _ hcell
  rw [pow_zero,mul_one] at h'
  exact ⟨hi.1,hcell.comparable,h'⟩

end SarnakK.Hecke
