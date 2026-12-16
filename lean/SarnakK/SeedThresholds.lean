module

public import SarnakK.SeedChoice
public import SarnakK.SeedParameters

/-!
# The binomial upper tail and a concrete product cut
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {n R ℓ : ℕ} {α γ : ℝ}

theorem Suitable.binomial (h : Suitable n R ℓ α) {m : ℕ} (he : m = 2^n) :
    (m+(R+6)*ℓ).choose m * (1+n) ≤ m^((R+8)*ℓ) := by
  let k := (R+6)*ℓ
  have hkm : k ≤ m := by rw [he]; exact h.width
  have hnm : 1+n ≤ m := by
    rw [he,add_comm]
    exact Nat.lt_two_pow_self
  have hm : 1 ≤ m := by omega
  have hk : 2^k ≤ m^ℓ := by
    rw [show k = (R+6)*ℓ from rfl,pow_mul,he]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) h.start) _
  rw [Nat.choose_symm_add]
  calc
    _ ≤ (m+k)^k * m := Nat.mul_le_mul (Nat.choose_le_pow _ _) hnm
    _ ≤ (2*m)^k * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^k * m^k * m := by rw [mul_pow]
    _ ≤ m^ℓ * m^k * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
    _ = m^(ℓ+k+1) := by rw [pow_succ,pow_add]
    _ ≤ m^((R+8)*ℓ) := by
      apply Nat.pow_le_pow_right hm
      unfold k
      have := h.large
      simp only [add_mul]
      omega

theorem Suitable.three (h : Suitable n R ℓ α) : 3 ≤ α*n := by
  have hl : (8:ℝ) ≤ ℓ := by exact_mod_cast h.large
  nlinarith only [h.left,hl,mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (Nat.cast_nonneg (α := ℝ) ℓ)]

variable (P : Prepared a n α γ)

def Prepared.cut (hg : 0 < γ) (h : Suitable n R ℓ α) : CutData P.D where
  μpos := P.mass_pos hg h.three
  U := (P.D.m:ℝ)^(R*ℓ)
  V := (P.D.m:ℝ)^((R+8)*ℓ)
  t := ℓ
  j := (R+2)*ℓ
  k := (R+6)*ℓ
  N := n
  atom := 2/(2:ℝ)^P.D.m
  pos := by
    have hm : 0 < P.D.m := lt_of_lt_of_le (by decide) P.valid
    positivity
  ordered := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ P.D.m from le_trans (by decide) P.valid))
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  dev := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.large)
  large := by have := h.start; omega
  small_atom := P.atom
  lower := by
    push_cast
    have hl : (8:ℝ) ≤ ℓ := by exact_mod_cast h.large
    linarith only [P.small_lo,P.atom_cost,h.left,hl]
  upper := by
    push_cast
    linarith only [P.small_hi,h.right]
  high := by exact_mod_cast h.binomial P.order

end SarnakK.Seed
