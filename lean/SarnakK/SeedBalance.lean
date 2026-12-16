module

public import SarnakK.RadialSlice
public import SarnakK.TimedBalance

/-!
# Simultaneous control of a multiplier and its inverse

Choose one unit per principal ideal, independently of the subsequent
test function. The compact set of angular representatives controls both
directions. Clearing the inverse by the ideal norm keeps the calculation
inside integral time multiplication.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Hecke Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "X" => mixedEmbedding.mixedSpace K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

set_option maxHeartbeats 1000000 in
theorem seed_inverse_bound (e : Coordinates K) (T : X →L[ℝ] (V →L[ℝ] V))
    (hT : ∀ x : 𝓞 K, T (arch K x) = timeMul e x)
    {a : ↥(normOne K)} {r C : ℝ} (hr : 0 < r)
    (hc : ‖T (a⁻¹).val.val‖ ≤ C)
    {d : 𝓞 K} (hd : d ≠ 0) (he : arch K d = r • a.val.val) (v : V) :
    r * ‖v‖ ≤ C * ‖timeMul e d v‖ := by
  let M := Ideal.absNorm (Ideal.span {d})
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hd)))
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (Ideal.span {d}))
  have hi : (a⁻¹).val.val * a.val.val = 1 := a.val.inv_mul
  have ha : r • arch K b = (M:ℝ) • (a⁻¹).val.val := by
    calc
      _ = (a⁻¹).val.val * (arch K d * arch K b) := by
        rw [he,smul_mul_assoc,mul_smul_comm,← mul_assoc,hi,one_mul]
      _ = _ := by
        rw [← map_mul,← hb,map_natCast]
        simp only [Nat.cast_smul_eq_nsmul,nsmul_eq_mul,mul_comm,M]
  have h₁ : r * ‖timeMul e b‖ ≤ (M:ℝ) * C := by
    rw [← hT,← Real.norm_of_nonneg hr.le,← norm_smul,← map_smul,ha,
      map_smul,norm_smul,Real.norm_of_nonneg hM.le]
    exact mul_le_mul_of_nonneg_left hc hM.le
  have h₂ : timeMul e b (timeMul e d v) = (M:ℝ) • v := by
    rw [← timeMul_mul,mul_comm,← hb,timeMul_natCast]
  apply le_of_mul_le_mul_left _ hM
  calc
    _ = r * ‖timeMul e b (timeMul e d v)‖ := by
      rw [h₂,norm_smul,Real.norm_of_nonneg hM.le,mul_left_comm]
    _ ≤ r * (‖timeMul e b‖ * ‖timeMul e d v‖) :=
      mul_le_mul_of_nonneg_left ((timeMul e b).le_opNorm _) hr.le
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)

set_option maxHeartbeats 1400000 in
theorem seed_balancing (e : Coordinates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : 𝓞 K, x ≠ 0 → ∃ (η : (𝓞 K)ˣ) (r : ℝ),
      0 < r ∧ r ^ dK = (Ideal.absNorm (Ideal.span {x}) : ℝ) ∧
      ‖timeMul e ((η : 𝓞 K)*x)‖ ≤ C*r ∧
      ∀ v, r * ‖v‖ ≤ C * ‖timeMul e ((η : 𝓞 K)*x) v‖ := by
  obtain ⟨A,hA,hrep⟩ := angular_representatives K
  obtain ⟨T,hT⟩ := timeMul_extension e
  have ht : Continuous (fun a : ↥(normOne K) => T a.val.val) :=
    T.continuous.comp (normOne_closedEmbedding K).continuous
  obtain ⟨C,hC,hc⟩ := ((hA.union (hA.image continuous_inv)).image ht).isBounded.exists_pos_norm_le
  refine ⟨C,hC,fun x hx => ?_⟩
  have hp : mixedEmbedding.norm (arch K x) ≠ 0 := by
    rw [norm_arch]
    exact Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp
      (mt Ideal.span_singleton_eq_bot.mp hx))
  have hr := radius_pos hp
  obtain ⟨a,ha,he⟩ := hrep (QuotientGroup.mk' (normUnits K).range (direction (arch K x)))
  have hm : (direction (arch K x))⁻¹ * a ∈ (normUnits K).range := QuotientGroup.eq.mp he.symm
  obtain ⟨η,hη⟩ := hm
  have hh : a = direction (arch K x) * normUnits K η := by rw [hη,mul_inv_cancel_left]
  have hz : arch K ((η : 𝓞 K) * x) = radius (arch K x) • a.val.val := by
    rw [hh,map_mul,mul_comm]
    change arch K x * arch K (η : 𝓞 K) =
      radius (arch K x) • ((direction (arch K x)).val.val * (normUnits K η).val.val)
    rw [direction_val hp,normUnits_val,smul_mul_assoc,smul_inv_smul₀ hr.ne']
  refine ⟨η,_,hr,by rw [radius_pow,norm_arch],?_,?_⟩
  · rw [← hT,hz,map_smul,norm_smul,Real.norm_of_nonneg hr.le,mul_comm]
    exact mul_le_mul_of_nonneg_right (hc _ ⟨a,Or.inl ha,rfl⟩) hr.le
  · exact seed_inverse_bound e T hT hr (hc _ ⟨a⁻¹,Or.inr ⟨a,ha,rfl⟩,rfl⟩)
      (mul_ne_zero η.ne_zero hx) hz

end SarnakK.OrdinaryLaw
