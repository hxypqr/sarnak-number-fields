module

public import SarnakK.CentredVolume
public import SarnakK.PrimeMass

/-!
# Uniform first moment for the line pattern error
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open PrimeClasses

theorem centred_first_moment (e : Coordinates K) (hv : CentredCounts e 2)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ i : ℕ in atTop,
      (∑ α ∈ centredBox e (C*((2^i:ℕ):ℝ)), principalMangoldt α) ≤
        D * ((2^i:ℕ):ℝ)^dK := by
  have hc := zero_lt_one.trans_le hC
  have h₁ := kaiTwoFormInput_of_average e centredSide_tendsto (centredOffset e) 2
    (kaiAverageInput_of_volume K _ 2 (CentredCounts.input e hv))
  have h₂ := prime_regular_of_twoForms e centredSide_tendsto (centredOffset e)
    (by decide : 2 ≤ 2) h₁
  obtain ⟨L,hL,hh⟩ := prime_mass_bound e (centredBox e) (by decide : 2 ≤ 2) h₂
  refine ⟨L * (C+1)^dK,by positivity,?_⟩
  have ht : Tendsto (fun i : ℕ => C*((2^i:ℕ):ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt
      (by decide : 1 < (2:ℕ)))).const_mul_atTop hc
  filter_upwards [ht.eventually hh] with i hi
  let P := (2:ℕ)^i
  let H := ⌊C*(P:ℝ)⌋₊ + 1
  have hp : 1 ≤ (P:ℝ) := by exact_mod_cast (show 1 ≤ P from Nat.succ_le_of_lt (by unfold P; positivity))
  have hH : 0 < H := by unfold H; positivity
  have hb : (H:ℝ) ≤ (C+1)*P := by
    unfold H
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ C*(P:ℝ) by positivity),hp]
  have h := hi H hH (fun y hy j => Nat.lt_succ_of_le ((mem_centredBox _ _ _).mp hy j))
  rw [div_le_iff₀ (by positivity)] at h
  rw [mul_assoc,← mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) hL.le)

end SarnakK.PrimeTransfer.MarkWave.Short
