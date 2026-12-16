module

public import SarnakK.RealizeKTwo

/-!
# The filtered inverse theorem at order one

An order-one correlation needs only a constant test on the trivial group.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse
open scoped Classical BigOperators

variable {N z : ℕ} {f : ℤ → ℝ}

theorem gowers_to_constant (hN : 0 < N) (hz : 0 < z)
    (hu : (z:ℝ)⁻¹ / 2 ≤ boxUniformity (positiveInterval N) 1 f) :
    (4*z:ℝ)⁻¹ ≤ ‖𝔼 n ∈ positiveInterval N, (f n:ℂ)‖ := by
  let : NeZero N := ⟨hN.ne'⟩
  have ht := cyclic_lower (k := 0) hz hu
  have hl : (4*z:ℝ)⁻¹ ≤ ‖𝔼 x, cyclic N f x‖ :=
    le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _) ht
  have he : (𝔼 x, cyclic N f x) = (𝔼 n ∈ positiveInterval N, (f n:ℂ))/2 := by
    rw [Fintype.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,cyclic,
      extendZero_sum (preserved N),positive_card,ZMod.card,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [he,norm_div,Complex.norm_ofNat] at hl
  exact hl.trans (div_le_self (norm_nonneg _) (by norm_num))

theorem filtered_one : FilteredAt 1 1 2 := by
  intro z hz
  have hd := budget_two 2 z
  refine ⟨by omega,?_⟩
  intro N hN f _ hu
  refine ⟨0,by omega,Torus.table 0 Nat.one_pos hd,fun _ => 1,⟨fun _ => ?_,
    fun _ _ _ => rfl,fun _ _ => ?_⟩,Torus.linear 0,Torus.adapted 0 Nat.one_pos hd,?_⟩
  · rw [norm_one]
    exact_mod_cast (show 1 ≤ budget 2 z by omega)
  · rw [sub_self,norm_zero]
    positivity
  simp only [mul_one]
  refine le_trans ?_ (gowers_to_constant (by omega) hz hu)
  rw [← one_div,← one_div]
  have h : 4*z ≤ budget 2 z := by simpa using budget_power 1 z
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)

end SarnakK.Hecke.CoordinateInverse
