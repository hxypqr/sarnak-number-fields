module

public import SarnakK.KaiKBoxExtract

/-!
# Uniform polynomial losses in passing from a boundary estimate to a cube
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

/-- With at most D cuts on either side and a scalar period ≤ D²,
a width D⁻¹⁰ times the natural scale leaves room for a D⁻¹⁰ mean.
All implicit constants are uniform in the edge and the scale. -/
theorem box_budget {d : ℕ} (hd : 0 < d) {M : ℝ} (hM : 1 ≤ M) :
    ∀ᶠ D : ℕ in atTop, ∀ (r : ℝ) (k b l : ℕ), 1 ≤ r → k ≤ D → 0 < b → b ≤ D^2 →
      (l:ℝ)*D^10 ≤ r →
      let N := ⌈M*r⌉₊
      b*l ≤ N ∧
      2*(k:ℝ)*10^d*((b*l:ℕ):ℝ)*(N:ℝ)^(d-1) + (2*(N:ℝ)+1)^d*((D^10:ℕ):ℝ)⁻¹ <
        ((2*D:ℝ)^5)⁻¹*r^d := by
  let A := 2*10^d*(M+1)^(d-1)
  let B := (2*(M+1)+1)^d
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (32*(A+B))),
    eventually_ge_atTop 1] with D hbig hD r k b l hr hk hb hb' hl
  let N := ⌈M*r⌉₊
  change 32*(A+B) < (D:ℝ) at hbig
  have h1 : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hD' := zero_lt_one.trans_le h1
  have hr' := zero_lt_one.trans_le hr
  have hM' := zero_lt_one.trans_le hM
  have hN : (N:ℝ) ≤ (M+1)*r := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ M*r by positivity)
    unfold N
    linarith
  have hR : ((b*l:ℕ):ℝ)*D^8 ≤ r := by
    calc
      _ ≤ (D:ℝ)^2*l*D^8 := by
        rw [Nat.cast_mul]
        gcongr
        exact_mod_cast hb'
      _ = (l:ℝ)*D^10 := by ring
      _ ≤ _ := hl
  refine ⟨?_,?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    refine (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h1 (n := 8))).trans
      (hR.trans ?_)
    exact (le_mul_of_one_le_left hr'.le hM).trans (Nat.le_ceil _)
  have hE : 2*(k:ℝ)*10^d*((b*l:ℕ):ℝ)*(N:ℝ)^(d-1)*D^7 ≤ A*r^d := by
    calc
      _ ≤ 2*(D:ℝ)*10^d*((b*l:ℕ):ℝ)*((M+1)*r)^(d-1)*D^7 := by gcongr
      _ = 2*10^d*((b*l:ℕ):ℝ)*D^8*((M+1)*r)^(d-1) := by ring
      _ = 2*10^d*(((b*l:ℕ):ℝ)*D^8)*((M+1)*r)^(d-1) := by ring
      _ ≤ 2*10^d*r*((M+1)*r)^(d-1) := by gcongr
      _ = A*r^d := by
        unfold A
        have he : r^d = r*r^(d-1) := by rw [← pow_succ',Nat.sub_add_cancel hd]
        rw [mul_pow, he]
        ring
  have hS : (2*(N:ℝ)+1)^d*((D^10:ℕ):ℝ)⁻¹*D^7 ≤ B*r^d := by
    rw [mul_assoc, Nat.cast_pow]
    calc
      _ ≤ ((2*(M+1)+1)*r)^d*(((D:ℝ)^10)⁻¹*D^7) := by
        gcongr
        linarith
      _ ≤ ((2*(M+1)+1)*r)^d * 1 := by
        gcongr
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact pow_le_pow_right₀ h1 (by norm_num)
      _ = B*r^d := by rw [mul_one, mul_pow]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (D:ℝ)^7 by positivity)
  rw [add_mul]
  refine (add_le_add hE hS).trans_lt ?_
  rw [← add_mul, mul_assoc, mul_comm (r^d) ((D:ℝ)^7), ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  rw [show ((2*D:ℝ)^5)⁻¹*D^7 = (D:ℝ)^2/32 by field_simp; ring]
  nlinarith

end SarnakK.PrimeTransfer.MarkGraph
