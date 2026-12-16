module

public import SarnakK.MixedKKaiEncoding

/-!
# Pulling an interval correlation back along an affine integer form
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke Hecke.CoordinateInverse
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


open OrdinaryLaw

def flattenTime (e : Coordinates K) (N : ℕ) (x : 𝓞 K) : ℤ :=
  digitMap e (extent N) x + (1-digitMap e (extent N) (centredOffset e N))

theorem coded_sum (e : Coordinates K) (N : ℕ) (M : ℝ)
    (f : 𝓞 K → ℝ) (w : ℤ → ℂ) :
    (𝔼 n ∈ positiveInterval (codeLength K (extent N)), (coded e N M f n:ℂ)*w n) =
      ((∑ x ∈ centredBox e N, (f x:ℂ)*w (flattenTime e N x)) / (M:ℂ)) /
        (codeLength K (extent N):ℂ) := by
  let H := extent N
  let a := centredOffset e N
  let F (x : 𝓞 K) := f (x+a)/M
  have hm (x : 𝓞 K) (hx : x ∈ cube e H) : digitMap e H x ∈ intSegment (codeLength K H) :=
    digit_mem e (extent_pos N) hx
  refine Eq.trans (mean_shift (codeLength K H) (digitLift (cube e H) (digitMap e H) F) w).symm ?_
  rw [Finset.expect_eq_sum_div_card,card_intSegment,
    digitLift_pairing (digit_preserves e (extent_pos N)) hm F (fun n => w (n+1))]
  change _ = ((∑ x ∈ (cube e H).image (·+a), (f x:ℂ)*w (flattenTime e N x)) /
    (M:ℂ)) / (codeLength K H:ℂ)
  conv_rhs => rw [Finset.sum_image (add_left_injective a).injOn,Finset.sum_div]
  apply congrArg (fun z : ℂ => z / (codeLength K H:ℂ))
  refine Finset.sum_congr rfl fun x _ => ?_
  have ht : flattenTime e N (x+a) = digitMap e H x + 1 := by
    rw [flattenTime,map_add]
    unfold a H
    abel
  rw [ht,← div_mul_eq_mul_div,← Complex.ofReal_div]

theorem centered_code_size (e : Coordinates K) (N : ℕ) :
    0 < (centredBox e N).card ∧ (centredBox e N).card ≤ codeLength K (extent N) := by
  rw [centredBox_card,Nat.floor_natCast,codeLength,extent_formula]
  exact ⟨by positivity,Nat.pow_le_pow_left (by omega) _⟩

theorem coded_correlation (e : Coordinates K) (N : ℕ) {M : ℝ} (hM : 1 ≤ M)
    (f : 𝓞 K → ℝ) (w : ℤ → ℂ) :
    ‖𝔼 n ∈ positiveInterval (codeLength K (extent N)), (coded e N M f n:ℂ)*w n‖ ≤
      ‖𝔼 x ∈ centredBox e N, (f x:ℂ)*w (flattenTime e N x)‖ := by
  have h := centered_code_size e N
  rw [coded_sum,Finset.expect_eq_sum_div_card,norm_div,norm_div,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hM),
    Complex.norm_natCast,Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right (div_le_self (norm_nonneg _) hM)
    (Nat.cast_nonneg _)).trans (div_le_div_of_nonneg_left (norm_nonneg _)
    (Nat.cast_pos.mpr h.1) (Nat.cast_le.mpr h.2))

theorem InverseAt.interval {s c L : ℕ} {T : Lie.Series} (h : Lie.InverseAt s c T)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/2) (hL : 0 < L) (f : ℤ → ℝ)
    (hf : ∀ n, |f n| ≤ 1) (hu : δ ≤ boxUniformity (positiveInterval L) (s+1) f) :
    Lie.Correlation T s c L δ (fun n => (f n:ℂ)) := by
  let M := 2^(s+1)*L
  let _ : NeZero M := ⟨by unfold M; positivity⟩
  have hm : 2*L ≤ M := Nat.mul_le_mul_right L (Nat.le_self_pow (by omega) _)
  refine h _ hd hd' L M hL le_rfl _ (fun n _ => ?_) ?_
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using
      (show ‖(f n:ℝ)‖ ≤ 1 by rw [Real.norm_eq_abs]; exact hf n)
  rw [Lie.interval_norm_eq hL hm]
  exact hu

end SarnakK.PrimeClasses.Kai
