module

public import SarnakK.SeedCentre

/-!
# The first periodic weight and the exact change of law

The lower and upper tests only depend on divisibility in a finite
quotient. The weight is invariant under multiplication by every unit.
Averaging with the uncut weight amounts to choosing a divisor with
probability proportional to its reciprocal norm.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open NumberField Finset
open scoped Classical BigOperators

variable {K β : Type} [Field K] [NumberField K] {T : Ideal (𝓞 K)}
    {B : Finset β} {d : β → 𝓞 K} {μ U V : ℝ}

def firstWeight (T : Ideal (𝓞 K)) (B : Finset β) (d : β → 𝓞 K)
    (μ U V : ℝ) (z : 𝓞 K ⧸ T) : ℝ :=
  if U ≤ weakCount T B d z ∧ weakCount T B d z ≤ V then
    μ⁻¹ * weakCount T B d z else 0

omit [NumberField K] in
theorem weakCount_unit (t : 𝓞 K ⧸ T) (ht : IsUnit t) (z : 𝓞 K ⧸ T) :
    weakCount T B d (t*z) = weakCount T B d z := by
  unfold weakCount
  refine sum_congr rfl fun i _ => ?_
  have he : Ideal.Quotient.mk T (d i) ∣ t*z ↔ Ideal.Quotient.mk T (d i) ∣ z := by
    obtain ⟨u,rfl⟩ := ht
    constructor
    · intro hz
      simpa using dvd_mul_of_dvd_right hz (↑(u⁻¹) : 𝓞 K ⧸ T)
    · exact fun hz => dvd_mul_of_dvd_right hz _
  simp only [he]

omit [NumberField K] in
theorem firstWeight_unit (t : 𝓞 K ⧸ T) (ht : IsUnit t) (z : 𝓞 K ⧸ T) :
    firstWeight T B d μ U V (t*z) = firstWeight T B d μ U V z := by
  simp only [firstWeight,weakCount_unit t ht]

omit [NumberField K] in
theorem firstWeight_bounds (hμ : 0 < μ) (hv : 0 ≤ V) (z : 𝓞 K ⧸ T) :
    0 ≤ firstWeight T B d μ U V z ∧ firstWeight T B d μ U V z ≤ μ⁻¹ * V := by
  unfold firstWeight
  split
  · rename_i h
    exact ⟨mul_nonneg (by positivity) (by rw [weakCount_eq_card]; positivity),
      mul_le_mul_of_nonneg_left h.2 (by positivity)⟩
  · exact ⟨le_rfl,by positivity⟩

theorem density_identity [Fintype (𝓞 K ⧸ T)] (B : Finset β) (d : β → 𝓞 K)
    (ht : ∀ i ∈ B, T ≤ Ideal.span {d i}) (hn : ∀ i ∈ B, d i ≠ 0)
    (μ : ℝ) (f : 𝓞 K ⧸ T → ℝ) :
    (∑ i ∈ B, (μ⁻¹ * invNorm (d i)) * 𝔼 x, f (Ideal.Quotient.mk T (d i) * x)) =
      𝔼 z, μ⁻¹ * weakCount T B d z * f z := by
  simp only [weakCount,mul_sum,sum_mul,expect_sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hp : 0 < (Ideal.absNorm (Ideal.span {d i}) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h =>
      hn i hi (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h))))
  have h := normalized_push (Ideal.Quotient.mk T (d i)) 0 hp f (principal_mass (ht i hi))
  simp only [sub_zero,add_zero] at h
  rw [invNorm,mul_assoc,h,mul_expect]
  refine expect_congr rfl fun z _ => ?_
  split <;> simp

end SarnakK.Seed
