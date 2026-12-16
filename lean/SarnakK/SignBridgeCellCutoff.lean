module

public import SarnakK.SignBridgeCellMass

/-!
# Uniform cutoffs for the two errors of approximate concatenation
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {A : BallSupply K} {P : Finset (𝓞 K)} {i h : ℕ} {ξ : ℝ}

theorem cell_count_threshold (A : BallSupply K) :
    ∀ᶠ i : ℕ in atTop, ∀ {u : ℕ}, 0 < u → u ≤ i →
      ∀ {ξ : ℝ} {P : Finset (𝓞 K)}, A.Cell i ξ (u:ℝ)⁻¹ P → i ≤ P.card := by
  let b := (2:ℝ)^dK
  have hd : 0 < dK := Module.finrank_pos
  have hb : 1 < b := one_lt_pow₀ (by norm_num) hd.ne'
  have hb' := zero_lt_one.trans hb
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt 3 hb).comp
    (tendsto_add_atTop_nat 1)).const_mul b
  rw [mul_zero] at ht
  filter_upwards [(tendsto_order.mp ht).2 (3/4) (by norm_num)] with i hi
  intro u hu hui ξ P hP
  have h₀ : ((i:ℝ)+1)^3 ≤ 3/4 * b^i := by
    change b * (((i+1:ℕ):ℝ)^3 / b^(i+1)) < 3/4 at hi
    rw [Nat.cast_add,Nat.cast_one,← mul_div_assoc,div_lt_iff₀ (by positivity),pow_succ b] at hi
    exact le_of_mul_le_mul_left (by linarith only [hi]) hb'
  have hui' : (u:ℝ) ≤ i := Nat.cast_le.mpr hui
  have h₁ : (i:ℝ)*((i:ℝ)+1) ≤ (u:ℝ)⁻¹ * (3/4) * b^i := by
    rw [mul_assoc,le_inv_mul_iff₀ (by positivity)]
    refine le_trans ?_ h₀
    rw [pow_succ,sq,← mul_assoc]
    gcongr <;> linarith
  exact Nat.cast_le (α:=ℝ) |>.mp
    (le_of_mul_le_mul_right (h₁.trans hP.card_lower) (by positivity))

theorem long_scale (hi : 0 < i) (hh : 2^i*(i+1)^7 ≤ h) :
    i * ((2^i:ℕ)^2) ≤ 2^i*h ∧
      (((2^i:ℕ):ℝ)^2 / ((2^i*h:ℕ):ℝ)) ≤ (i:ℝ)⁻¹ := by
  have h₁ : 2^i*i ≤ h :=
    (Nat.mul_le_mul_left _ ((Nat.le_succ i).trans (Nat.le_self_pow (by decide : 7 ≠ 0) _))).trans hh
  have h₂ : i*(2^i)^2 ≤ 2^i*h := by
    rw [sq,mul_comm i, mul_assoc]
    exact Nat.mul_le_mul_left _ h₁
  have hp : 0 < 2^i*h := lt_of_lt_of_le (by positivity) h₂
  refine ⟨h₂,?_⟩
  rw [div_le_iff₀ (by positivity),le_inv_mul_iff₀ (by positivity)]
  exact_mod_cast h₂

end SarnakK.PrimeTransfer.MarkWave
