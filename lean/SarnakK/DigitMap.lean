module

public import SarnakK.Embedding
public import SarnakK.CubeCount

/-!
# Integer coding for the box inverse theorem

Number the target interval from zero. In base 4H the signed digits of
a difference of two differences are strictly smaller than the base
in absolute value. Thus a vanishing code forces each signed digit to
vanish, even when the original increments point in opposite directions.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped NumberField BigOperators

private theorem digit_step {n : ℕ} (b : ℤ) (f : Fin (n+1) → ℤ) :
    (∑ i, f i * b ^ i.val) = f 0 + (∑ i : Fin n, f i.succ * b ^ i.val) * b := by
  rw [Fin.sum_univ_succ, Finset.sum_mul]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_assoc]

private theorem zero_digits {n : ℕ} (b : ℤ) (hb : 0 < b) (f : Fin n → ℤ)
    (hs : ∀ i, (f i).natAbs < b.natAbs) (hz : (∑ i, f i * b ^ i.val) = 0) :
    ∀ i, f i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [digit_step] at hz
    have hd : b ∣ f 0 := by
      refine ⟨-(∑ i : Fin n, f i.succ * b ^ i.val), ?_⟩
      rw [mul_neg, mul_comm]
      exact eq_neg_of_add_eq_zero_left hz
    have h₀ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (hs 0)
    rw [h₀, zero_add] at hz
    have ht := ih (fun i => f i.succ) (fun i => hs i.succ) ((mul_eq_zero.mp hz).resolve_right hb.ne')
    exact fun i => Fin.cases (motive := fun j => f j = 0) h₀ ht i

private theorem digit_interval {n : ℕ} (b : ℤ) (hb : 0 < b) (f : Fin n → ℤ)
    (hs : ∀ i, 0 ≤ f i ∧ f i < b) :
    0 ≤ (∑ i, f i * b ^ i.val) ∧ (∑ i, f i * b ^ i.val) < b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hp, ht⟩ := ih (fun i => f i.succ) (fun i => hs i.succ)
    have htail : (∑ i : Fin n, f i.succ * b ^ i.val) + 1 ≤ b ^ n := by omega
    have hm := mul_le_mul_of_nonneg_right htail hb.le
    rw [add_mul, one_mul] at hm
    rw [digit_step, pow_succ]
    have h₀ := hs 0
    exact ⟨add_nonneg h₀.1 (mul_nonneg hp hb.le), by omega⟩

variable {K : Type} [Field K] [NumberField K]

def digitMap (e : Coordinates K) (H : ℕ) : 𝓞 K →+ ℤ where
  toFun x := ∑ i, e x i * ((4 * H : ℕ) : ℤ) ^ i.val
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem digit_preserves (e : Coordinates K) {H : ℕ} (hH : 0 < H) :
    PreservesDiff (cube e H) (digitMap e H) := by
  intro x hx y hy z hz w hw he
  have hcode : digitMap e H ((x-y) - (z-w)) = 0 := by rw [map_sub, he, sub_self]
  apply sub_eq_zero.mp
  apply e.injective
  rw [map_zero]
  funext i
  refine zero_digits ((4 * H : ℕ) : ℤ) (by positivity) (e ((x-y) - (z-w))) ?_ hcode i
  intro j
  simp only [map_sub, Pi.sub_apply]
  have h₁ := (mem_cube_coords e H x).mp hx j
  have h₂ := (mem_cube_coords e H y).mp hy j
  have h₃ := (mem_cube_coords e H z).mp hz j
  have h₄ := (mem_cube_coords e H w).mp hw j
  omega

theorem digit_mem (e : Coordinates K) {H : ℕ} (hH : 0 < H)
    {x : 𝓞 K} (hx : x ∈ cube e H) :
    digitMap e H x ∈ Finset.Ico (0 : ℤ) (↑((4 * H)^Module.finrank ℚ K : ℕ)) := by
  rw [Finset.mem_Ico, Nat.cast_pow]
  refine digit_interval ((4 * H : ℕ) : ℤ) (by positivity) (e x) ?_
  intro i
  have hi := (mem_cube_coords e H x).mp hx i
  omega

end SarnakK
