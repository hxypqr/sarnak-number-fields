module

public import SarnakK.Diagonal

/-!
# Choosing a dyadic interval inside a subpower side length

Taking the integer logarithm in base `2 ^ (k * D * D)` keeps both
endpoints integral. The upper comparison also holds at indices where
the side length vanishes.
-/

@[expose] public section
namespace SarnakK.PrimeTransfer
open Filter

/-- The two indices diverge at a fixed ratio, while the upper dyadic
scale raised to the prescribed power still fits inside the side length. -/
theorem dyadic_indices {H : ℕ → ℕ} {X : ℕ → ℝ}
    (hh : Tendsto H atTop atTop) (hs : Subpower H X)
    {D k : ℕ} (hD : 1 < D) (hk : 1 ≤ k) :
    ∃ a b : ℕ → ℕ, Tendsto a atTop atTop ∧ Tendsto b atTop atTop ∧
      (∀ j, b j = D * a j) ∧ Subpower (fun j => 2 ^ b j) X ∧
      (∀ᶠ j in atTop, 2 ^ (k * D * b j) ≤ H j) ∧
      ∀ j, H j < 2 ^ (k * D * (D * (a j + 1))) := by
  let B := (2 : ℕ) ^ (k * D * D)
  have hd : 0 < D := by omega
  have ht : 0 < k := by omega
  have hkD : 0 < k * D := Nat.mul_pos ht hd
  have hB : 1 < B := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (Nat.mul_pos hkD hd).ne'
  let a (j : ℕ) := Nat.log B (H j)
  let b (j : ℕ) := D * a j
  have ha : Tendsto a atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [hh.eventually (eventually_ge_atTop (B ^ r))] with j hj
    exact Nat.le_log_of_pow_le hB hj
  have hb : Tendsto b atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [ha.eventually (eventually_ge_atTop r)] with j hj
    exact hj.trans (by simpa only [one_mul] using Nat.mul_le_mul_right (a j) hD.le)
  have hlo : ∀ᶠ j in atTop, 2 ^ (k * D * b j) ≤ H j := by
    filter_upwards [hh.eventually (eventually_gt_atTop 0)] with j hj
    unfold b
    rw [← Nat.mul_assoc (k * D) D, pow_mul]
    exact Nat.pow_log_le_self B hj.ne'
  refine ⟨a, b, ha, hb, fun _ => rfl, ?_, hlo, ?_⟩
  · intro r
    filter_upwards [hs r, hlo] with j hx hj
    have he : b j ≤ k * D * b j := by
      simpa only [one_mul] using Nat.mul_le_mul_right (b j) (show 1 ≤ k * D from hkD)
    have hpow := (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) he).trans hj
    have hcast : ((2 ^ b j : ℕ) : ℝ) ≤ (H j : ℝ) := by exact_mod_cast hpow
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hcast r).trans hx
  · intro j
    rw [← Nat.mul_assoc (k * D) D, pow_mul]
    exact Nat.lt_pow_succ_log_self hB (H j)

end SarnakK.PrimeTransfer
