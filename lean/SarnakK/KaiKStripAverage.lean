module

public import SarnakK.KaiKStripBoundary

/-!
# Passing from an arbitrary strip cell to a full cube by averaging
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "IdlK" => Ideal (𝓞 K)
local notation "R" => 𝓞 K

variable {I T : Ideal (𝓞 K)} {a : 𝓞 K} {L : ℝ}

local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {H : ℝ} {t x : 𝓞 K} {l b : ℕ}

omit [NumberField K] in
theorem shift_error (A : Finset R) (t : R)
    {f : R → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ x ∈ A, f x) - ∑ x ∈ A, f (x+t)‖ ≤ 2 * ((A.image (· + t) \ A).card:ℝ) := by
  have h : Function.Injective (fun x : R => x+t) := add_left_injective t
  let B := A.image (· + t)
  have hb : B.card = A.card := Finset.card_image_of_injective A h
  have hc (D : Finset R) : ‖∑ x ∈ D, f x‖ ≤ (D.card:ℝ) := by
    simpa using norm_sum_le_of_le D (fun x _ => hf x)
  rw [← Finset.sum_image (f := f) h.injOn,← Finset.sum_sdiff_sub_sum_sdiff]
  refine (norm_sub_le ..).trans ((add_le_add (hc (A \ B)) (hc (B \ A))).trans ?_)
  rw [Finset.card_sdiff_comm hb.symm,two_mul]

theorem shift_small {η : ℝ} (hH : 1 ≤ H) (hl : 0 < l) (ht : t ∈ cube e l)
    {A : Finset R} (ha : A ⊆ centredBox e (H+1))
    (hd : ∀ y : R, Departures (fun i : ℕ => y + i • t ∈ A) b)
    (hs : 4*(b:ℝ)*l ≤ η*H) {f : R → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ x ∈ A, f x) - ∑ x ∈ A, f (x+t)‖ ≤ η/2 * (7*H)^dK := by
  refine (shift_error A t hf).trans (le_of_mul_le_mul_right ?_ (show 0 < H by linarith))
  have hc := cover_count_real hH hl ht ha hd
  linarith only [hc,mul_le_mul_of_nonneg_left hs (show 0 ≤ (7*H)^dK by positivity)]

theorem average_large {η : ℝ} (hH : 1 ≤ H) (hl : 0 < l) (hη : 0 < η)
    {A : Finset R} (ha : A ⊆ centredBox e (H+1))
    (hd : ∀ t ∈ cube e l, ∀ y : R, Departures (fun i : ℕ => y + i • t ∈ A) b)
    (hs : 4*(b:ℝ)*l ≤ η*H) {f : R → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (hh : η * (7*H)^dK < ‖∑ x ∈ A, f x‖) :
    ∃ x ∈ A, η/2 * (l:ℝ)^dK < ‖∑ t ∈ cube e l, f (x+t)‖ := by
  have hA : (A.card:ℝ) ≤ (7*H)^dK := by
    refine (Nat.cast_le.mpr (Finset.card_le_card ha)).trans ?_
    rw [OrdinaryLaw.centredBox_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity)
      (by linarith [Nat.floor_le (by linarith : 0 ≤ H+1)]) _
  by_contra! hn
  let B := ∑ t ∈ cube e l, ∑ x ∈ A, f (x+t)
  have hB : ‖B‖ ≤ (7*H)^dK * (η/2 * (l:ℝ)^dK) := by
    unfold B
    rw [Finset.sum_comm]
    refine (norm_sum_le_of_le _ hn).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hA (by positivity)
  have hc : ‖(∑ _t ∈ cube e l, ∑ x ∈ A, f x) - B‖ ≤
      (l:ℝ)^dK * (η/2 * (7*H)^dK) := by
    unfold B
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ (fun t ht => shift_small hH hl ht ha (hd t ht) hs hf)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,card_cube,Nat.cast_pow]
  have hx := (norm_le_norm_sub_add _ B).trans (add_le_add hc hB)
  rw [Finset.sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast,card_cube,Nat.cast_pow] at hx
  linarith only [hx,mul_lt_mul_of_pos_left hh (show 0 < (l:ℝ)^dK by positivity)]

end SarnakK.PrimeClasses.Kai.Vaughan
