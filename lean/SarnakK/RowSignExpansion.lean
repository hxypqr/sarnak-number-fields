module

public import SarnakK.RowSignRealPull
public import SarnakK.MarkWaveRepresentatives
public import SarnakK.RowBridgeInverse

/-!
# Uniform expansion of homogeneous columns at a prime scale
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw ColourMatrix
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

open Hecke Filter PrimeTransfer Frequency

set_option maxHeartbeats 1200000 in
theorem pull_norms (e : Coordinates K) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : 𝓞 K, a ≠ 0 → ∀ X : ℝ, 0 < X →
      (∀ x : V, ‖timeMul e a x‖ ≤ X * ‖x‖) →
      ∀ Y : ℝ, 0 < Y → (∀ x : V, Y * ‖x‖ ≤ ‖timeMul e a x‖) →
      ∀ v : Powers J d → ℝ, ‖applyReal (pullMatrix e d a) v‖ ≤ C * X^d * ‖v‖ ∧
        ‖v‖ * Y^d ≤ C * ‖applyReal (pullMatrix e d a) v‖ := by
  obtain ⟨A,hA,ha⟩ := block_bound J d
  let m : ℝ := Fintype.card (Powers J d)
  have hm : 0 ≤ m := by unfold m; positivity
  refine ⟨A*m + 1,by positivity,?_⟩
  intro a hne X hX hx Y hY hy v
  let w := applyReal (pullMatrix e d a) v
  have h (x : V) : eval x (assemble w) = eval (timeMul e a x) (assemble v) := by
    unfold w
    rw [← realPull_assemble,realPull_eval]
  have hb (u : Powers J d → ℝ) (H : ℝ) (hH : 0 < H) (z : Powers J d → ℝ)
      (hu : ∀ x : V, ‖x‖ ≤ H → |eval x (assemble u)| ≤ m * ‖z‖) :
      ‖u‖ * H^d ≤ (A*m+1) * ‖z‖ := by
    have ht := ha _ (assemble_homogeneous u).totalDegree_le _ _ hH (by positivity) hu
    rw [block_assemble,← mul_assoc] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _))
  constructor
  · have ht := hb w (X⁻¹) (by positivity) v fun x hx' => by
      rw [h]
      refine assemble_bound _ ((hx x).trans ?_)
      exact (mul_le_mul_of_nonneg_left hx' hX.le).trans_eq (mul_inv_cancel₀ hX.ne')
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < X^d),
      mul_right_comm] at ht
    exact ht
  apply hb v Y hY w
  intro y hy'
  obtain ⟨x,rfl⟩ := (timeMulEquiv e hne).surjective y
  rw [timeMulEquiv_apply] at hy' ⊢
  rw [← h]
  apply assemble_bound
  exact le_of_mul_le_mul_left (((hy x).trans hy').trans_eq (mul_one Y).symm) hY

set_option maxHeartbeats 1400000 in
theorem prime_expansion (e : Coordinates K) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ Q : ℕ in atTop, ∀ A : BallSupply K, ∀ p ∈ A.T Q, ∀ v : Powers J d → ℝ,
      ‖applyReal (pullMatrix e d p) v‖ ≤ (Q:ℝ)^(d+1) * ‖v‖ ∧
      ‖v‖ ≤ 2⁻¹ * ‖applyReal (pullMatrix e d p) v‖ := by
  obtain ⟨A,hA,h⟩ := pull_norms e d
  obtain ⟨C,hC,hc⟩ := MarkWave.multiplier_bound e
  obtain ⟨T,hT⟩ := timeMul_extension e
  let D := 2 * ‖T‖ + 1
  have hD : 0 < D := by unfold D; positivity
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (A * C^d)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * A * D^d))]
    with Q hQ hu hl
  have hq : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hq' : 0 < (Q:ℝ) := zero_lt_one.trans_le hq
  intro B p hp v
  have hne : p ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr (B.bounds Q p hp).1.ne_zero
  have hm (x : V) : (Q:ℝ)/D * ‖x‖ ≤ ‖timeMul e p x‖ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hD,mul_comm _ D]
    exact (dyadic_inverse_bound T hT hQ hne (B.scaled Q p hp) x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  obtain ⟨hu',hl'⟩ := h p hne (C*Q) (by positivity)
    (fun x => ((timeMul e p).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hc B Q p hp) (norm_nonneg _)))
    _ (by positivity) hm v
  constructor
  · rw [mul_pow,← mul_assoc] at hu'
    rw [pow_succ,mul_comm ((Q:ℝ)^d)]
    exact hu'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (by positivity)) (norm_nonneg _))
  · have h' : 2 * A ≤ ((Q:ℝ)/D)^d := by
      rw [div_pow,le_div_iff₀ (by positivity : 0 < D^d)]
      exact hl.trans (le_self_pow₀ hq hd.ne')
    apply le_of_mul_le_mul_right _ (show 0 < 2 * A by positivity)
    exact ((mul_le_mul_of_nonneg_left h' (norm_nonneg _)).trans hl').trans_eq (by ring)

end SarnakK.SimLift
