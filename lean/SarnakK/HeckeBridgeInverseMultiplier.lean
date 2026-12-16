module

public import SarnakK.MarkWaveRepresentatives

/-!
# Inverse multiplier bounds on real times in one dyadic prime window
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

open Frequency Hecke OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {p r : 𝓞 K}
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

theorem inverse_arch_bound (hn : 0 < n) (hp : (n:ℝ)⁻¹ • arch K p ∈ dyadicWindow K)
    (hr : p*r = (m:𝓞 K)) :
    ‖arch K r‖ ≤ 2*m / (n:ℝ) := by
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
  refine Finset.sup'_le _ _ ?_
  intro v _
  rw [show mixedEmbedding.normAtPlace v (arch K r) = v (r:K)
    from mixedEmbedding.normAtPlace_apply v (r:K),← InfinitePlace.norm_embedding_eq,
    le_div_iff₀ (Nat.cast_pos.mpr hn)]
  have ht : ‖v.embedding (p:K)‖ * ‖v.embedding (r:K)‖ = (m:ℝ) := by
    rw [← norm_mul,← map_mul]
    have he : (p:K)*(r:K) = (m:K) := by
      simp only [RingOfIntegers.coe_eq_algebraMap,← map_mul,hr,map_natCast]
    rw [he,map_natCast,Complex.norm_natCast]
  linarith only [ht,mul_le_mul_of_nonneg_right (scaled_arch_bounds hn hp v.embedding).1
    (norm_nonneg (v.embedding (r:K)))]

theorem inverse_multiplier_bound (e : Coordinates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {p : 𝓞 K}, 0 < n → p ≠ 0 →
      (n:ℝ)⁻¹ • arch K p ∈ dyadicWindow K → ∀ x : V,
      (n:ℝ)*‖x‖ ≤ C * ‖timeMul e p x‖ := by
  obtain ⟨T,hT⟩ := timeMul_extension e
  refine ⟨2*(‖T‖+1),by positivity,?_⟩
  intro n p hn hp h x
  let I := Ideal.span ({p} : Set (𝓞 K))
  let m := I.absNorm
  have hi : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hp
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi))
  have hd : p ∣ (m:𝓞 K) := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I)
  obtain ⟨r,hr⟩ := hd
  have h₁ : ‖timeMul e r‖ ≤ (‖T‖+1)*(2*m / (n:ℝ)) := by
    rw [← hT]
    exact (T.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (inverse_arch_bound hn h hr.symm) (norm_nonneg _) (by positivity))
  have h₂ := ((timeMul e r).le_opNorm (timeMul e p x)).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  rw [← timeMul_mul,mul_comm r,← hr,timeMul_natCast,norm_smul,Real.norm_of_nonneg hm.le] at h₂
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  field_simp at h₂
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h₂

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
