module

public import SarnakK.HeckePrimeIntegral

/-! # A uniform majorant for the higher Hecke prime powers -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def high (q : PrimeIndex K) : PrimeIndex K := (q.1,q.2+1)
def halfIndex (q : PrimeIndex K) : PrimeIndex K := (q.1,q.2/2)

theorem coeff_dom (χ : HeckeCharacter K) (p : HeightOneSpectrum (𝓞 K)) (n m : ℕ) :
    ‖coeff χ (powerIdeal (p,n))‖ ≤
      ‖coeff (1 : HeckeCharacter K) (powerIdeal (p,m))‖ := by
  rw [coeff_power, coeff_power]
  change ‖primeValue χ p ^ (n+1)‖ ≤ ‖primeValue (1 : HeckeCharacter K) p ^ (m+1)‖
  unfold primeValue
  split
  next h =>
    split
    · simp
    next hn => exact (hn ⟨fun _ _ => rfl,h.2⟩).elim
  next => simp

theorem half_power_le (q : PrimeIndex K) :
    (Ideal.absNorm (powerIdeal (halfIndex q))) ^ 2 ≤ Ideal.absNorm (powerIdeal (high q)) := by
  have hp := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp q.1.ne_bot)
  simp only [halfIndex,high,powerIdeal,map_pow,← pow_mul]
  exact Nat.pow_le_pow_right hp (by omega)

theorem high_pointwise {X R B θ : ℝ} (hX : 0 < X) (hR : 0 < R) (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (χ : HeckeCharacter K) (f : ℝ → ℂ) (hb : ∀ x, 0 < x → ‖f x‖ ≤ B)
    (hs : ∀ x, R < x → f x = 0) (q : PrimeIndex K) :
    ‖smoothTerm χ f X (high q)‖ ≤
      ‖powerTerm (1 : HeckeCharacter K) ((2*θ : ℝ) : ℂ) (halfIndex q)‖ * (B * (R*X)^θ) := by
  let L := powerIdeal (halfIndex q)
  let N := powerIdeal (high q)
  let t := ((Ideal.absNorm L : ℝ)^2)^θ
  have hL : 0 < (Ideal.absNorm L : ℝ) := Nat.cast_pos.mpr (powerNorm_pos (halfIndex q))
  have ht : 0 < t := Real.rpow_pos_of_pos (pow_pos hL _) _
  have hN : 0 < (Ideal.absNorm N : ℝ) := Nat.cast_pos.mpr (powerNorm_pos (high q))
  have hc : ‖coeff χ N‖ ≤ ‖coeff (1 : HeckeCharacter K) L‖ :=
    coeff_dom χ q.1 (q.2+1) (q.2/2)
  have hn : ‖powerTerm (1 : HeckeCharacter K) ((2*θ : ℝ) : ℂ) (halfIndex q)‖ =
      ‖(powerLog q : ℂ)‖ * (‖coeff (1 : HeckeCharacter K) L‖ * t⁻¹) := by
    rw [powerTerm,idealTerm,norm_mul,norm_mul,
      Complex.norm_natCast_cpow_of_pos (powerNorm_pos (halfIndex q)),
      Complex.neg_re,Complex.ofReal_re,Real.rpow_neg (Nat.cast_nonneg _),
      Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_two] <;> rfl
  by_cases h : R < (Ideal.absNorm N : ℝ) / X
  · change ‖(powerLog q : ℂ) * coeff χ N * f ((Ideal.absNorm N : ℝ)/X)‖ ≤ _
    rw [hs _ h,mul_zero,norm_zero]
    positivity
  have ht' : t ≤ (R*X)^θ := by
    refine Real.rpow_le_rpow (sq_nonneg (Ideal.absNorm L : ℝ)) ?_ hθ
    refine le_trans ?_ ((div_le_iff₀ hX).mp (le_of_not_gt h))
    exact_mod_cast half_power_le q
  rw [hn, smoothTerm, norm_mul, norm_mul]
  calc
    _ ≤ ‖(powerLog q : ℂ)‖ * ‖coeff (1 : HeckeCharacter K) L‖ * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
        (hb _ (div_pos hN hX)) (norm_nonneg _) (by positivity)
    _ = ‖(powerLog q : ℂ)‖ * (‖coeff (1 : HeckeCharacter K) L‖ * t⁻¹) * (B*t) := by
      field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' hB) (by positivity)

end SarnakK.Hecke
