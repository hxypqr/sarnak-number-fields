module

public import SarnakK.BoxResidue
public import SarnakK.IdealPair
public import SarnakK.PrimeTransfer

/-!
# Counting prime divisibility marks on translated coordinate boxes

For ideals of index at most the side length, the error is at most
d (2 N)^(d-1). The factor given by the index in the boundary estimate
cancels with the denominator. Two distinct prime ideals are handled by
applying the same estimate to their product.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def boxMarkError (K : Type) [Field K] [NumberField K] (N : ℕ) : ℝ :=
  (Module.finrank ℚ K : ℝ) * (2 * (N : ℝ)) ^ (Module.finrank ℚ K - 1)

theorem boxMarkError_nonneg (K : Type) [Field K] [NumberField K] (N : ℕ) :
    0 ≤ boxMarkError K N := by
  unfold boxMarkError
  positivity

private theorem box_power_gap (d : ℕ) {x y L : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L) :
    y ^ d - x ^ d ≤ (d : ℝ) * L ^ (d - 1) * (y - x) := by
  rw [← geom_sum₂_mul y x d]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hxy)
  calc
    _ ≤ ∑ _i ∈ Finset.range d, L ^ (d - 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have he : i + (d - 1 - i) = d - 1 := by omega
      exact (mul_le_mul (pow_le_pow_left₀ (hx.trans hxy) hy i)
        (pow_le_pow_left₀ hx (hxy.trans hy) (d - 1 - i)) (pow_nonneg hx _)
        (pow_nonneg ((hx.trans hxy).trans hy) _)).trans_eq (by rw [← pow_add, he])
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem box_bracket {N m d C : ℕ} (hm : 0 < m) (h : m ≤ N)
    (hlo : (N - m) ^ d ≤ m * C) (hup : m * C ≤ (N + m) ^ d) :
    (N : ℝ) ^ d / m - (d : ℝ) * (2 * (N : ℝ)) ^ (d - 1) ≤ C ∧
    (C : ℝ) ≤ (N : ℝ) ^ d / m + (d : ℝ) * (2 * (N : ℝ)) ^ (d - 1) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h' : (m : ℝ) ≤ N := Nat.cast_le.mpr h
  have hlo' : ((N : ℝ) - m) ^ d ≤ (m : ℝ) * C := by
    rw [← Nat.cast_sub h]
    exact_mod_cast hlo
  have hup' : (m : ℝ) * C ≤ ((N : ℝ) + m) ^ d := by exact_mod_cast hup
  have hl := box_power_gap d (y := (N : ℝ)) (L := 2 * (N : ℝ))
    (sub_nonneg.mpr h') (sub_le_self _ hm'.le) (by linarith only [h',hm'])
  have hu := box_power_gap d (x := (N : ℝ)) (y := (N : ℝ) + m) (L := 2 * (N : ℝ))
    (Nat.cast_nonneg _) (le_add_of_nonneg_right hm'.le) (by linarith only [h'])
  rw [sub_sub_cancel] at hl
  rw [add_sub_cancel_left] at hu
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hm']
    exact (sub_le_iff_le_add.mp hl).trans
      ((add_le_add le_rfl hlo').trans_eq (by ring))
  · rw [← sub_le_iff_le_add, le_div_iff₀ hm']
    rw [sub_mul, sub_le_iff_le_add, mul_comm (C : ℝ), add_comm]
    exact hup'.trans (sub_le_iff_le_add.mp hu)

theorem box_ideal_count (e : Coordinates K) (z : 𝓞 K) (N : ℕ) (T : Ideal (𝓞 K))
    (hT : T ≠ ⊥) (hs : Ideal.absNorm T ≤ N) :
    let B := (cube e N).image (fun i => z + i)
    (B.card : ℝ) / Ideal.absNorm T - boxMarkError K N ≤
      (∑ n ∈ B, if n ∈ T then (1 : ℝ) else 0) ∧
    (∑ n ∈ B, if n ∈ T then (1 : ℝ) else 0) ≤
      (B.card : ℝ) / Ideal.absNorm T + boxMarkError K N := by
  have hm : 0 < Ideal.absNorm T := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hT)
  have hi : Function.Injective (fun i : 𝓞 K => z + i) := fun _ _ h => add_left_cancel h
  have hc : ((cube e N).image (fun i => z + i)).card = N ^ Module.finrank ℚ K := by
    rw [Finset.card_image_of_injective _ hi, card_cube]
  obtain ⟨hlo,hup⟩ := box_residue_count e T hT z N
  simp only [boxMarkError, Finset.sum_boole, hc, Nat.cast_pow]
  exact box_bracket hm hs hlo hup

theorem box_mark_count (e : Coordinates K) (z : 𝓞 K) (N : ℕ) {p : 𝓞 K}
    (hp : Prime (Ideal.span {p})) (hs : ‖normN p‖ ≤ (N : ℝ)) :
    let B := (cube e N).image (fun i => z + i)
    (B.card : ℝ) / ‖normN p‖ - boxMarkError K N ≤
      (∑ n ∈ B, if n ∈ Ideal.span {p} then (1 : ℝ) else 0) ∧
    (∑ n ∈ B, if n ∈ Ideal.span {p} then (1 : ℝ) else 0) ≤
      (B.card : ℝ) / ‖normN p‖ + boxMarkError K N := by
  simp only [normN, Complex.norm_natCast] at hs ⊢
  exact box_ideal_count e z N _ hp.ne_zero (Nat.cast_le.mp hs)

theorem box_mark_pair (e : Coordinates K) (z : 𝓞 K) (N : ℕ) {p q : 𝓞 K}
    (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (hne : Ideal.span {p} ≠ Ideal.span {q}) (hs : ‖normN p‖ * ‖normN q‖ ≤ (N : ℝ)) :
    let B := (cube e N).image (fun i => z + i)
    (∑ n ∈ B, (if n ∈ Ideal.span {p} then (1 : ℝ) else 0) *
      (if n ∈ Ideal.span {q} then (1 : ℝ) else 0)) ≤
      (B.card : ℝ) / (‖normN p‖ * ‖normN q‖) + boxMarkError K N := by
  let I := Ideal.span ({p} : Set (𝓞 K))
  let J := Ideal.span ({q} : Set (𝓞 K))
  have hcop : IsCoprime I J := prime_ideal_coprime (Ideal.isPrime_of_prime hp) hp.ne_zero
    (Ideal.isPrime_of_prime hq) hq.ne_zero hne
  have hprod : I * J ≠ ⊥ := by
    apply Ideal.absNorm_eq_zero_iff.not.mp
    rw [map_mul]
    exact mul_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero)
      (Ideal.absNorm_eq_zero_iff.not.mpr hq.ne_zero)
  have hm : (Ideal.absNorm (I * J) : ℝ) = ‖normN p‖ * ‖normN q‖ := by
    simp only [map_mul, Nat.cast_mul, normN, Complex.norm_natCast, I, J]
  have hsize : Ideal.absNorm (I * J) ≤ N := Nat.cast_le.mp (hm.le.trans hs)
  have hcount := (box_ideal_count e z N (I * J) hprod hsize).2
  rw [hm] at hcount
  refine le_of_eq_of_le (Finset.sum_congr rfl ?_) hcount
  intro n _
  have hiff : n ∈ I * J ↔ n ∈ I ∧ n ∈ J := by
    rw [Ideal.mul_eq_inf_of_isCoprime hcop] <;> rfl
  change (if n ∈ I then (1 : ℝ) else 0) * (if n ∈ J then (1 : ℝ) else 0) =
    if n ∈ I * J then (1 : ℝ) else 0
  by_cases hi : n ∈ I <;> by_cases hj : n ∈ J <;> simp [hiff, hi, hj]

end SarnakK.PrimeTransfer
