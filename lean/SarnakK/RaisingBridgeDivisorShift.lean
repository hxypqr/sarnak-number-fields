module

public import SarnakK.HeckeBridgeProfiles

/-!
# Absolute harmonic mass after imposing one prime divisor

The multiple q times the enlarged lower annulus contains every
divisible point in the original annulus. Summing over this image
preserves the reciprocal norm factor exactly.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Frequency

theorem divisor_shift {n : ℕ} {L X : ℝ} {q : 𝓞 K} (hn : 0 < n) (hL : 0 < L)
    (hq : Prime (Ideal.span {q})) (hs : (n : ℝ)⁻¹ • arch K q ∈ dyadicWindow K)
    (F : 𝓞 K → ℝ) (hf : ∀ m, 0 ≤ F m) :
    ∑ x ∈ annulus K (2*L) X,
        (if q ∣ x then F (quotient q x) else 0) / ‖normN x‖ ≤
      (1 / ‖normN q‖) * ∑ y ∈ annulus K (4*L) (X / n), F y / ‖normN y‖ := by
  let S := annulus K (2*L) X
  let T := annulus K (4*L) (X/n)
  let f (x : 𝓞 K) := F (quotient q x)/‖normN x‖
  have hsub : S.filter (fun x => q ∣ x) ⊆ T.image (q*·) := by
    intro x hx
    obtain ⟨hx,⟨m,rfl⟩⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_image.mpr ⟨m,dyadic_mem_annulus_of_mul hn hL hs hx,rfl⟩
  have hq' := (prime_sign hq).1
  calc
    _ = ∑ x ∈ S.filter (fun x => q ∣ x), f x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split <;> simp [f]
    _ ≤ ∑ x ∈ T.image (q*·), f x := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => div_nonneg (hf _) (norm_nonneg _))
    _ = _ := by
      rw [Finset.sum_image (fun _ _ _ _ he => mul_left_cancel₀ hq' he),Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold f
      rw [quotient_mul hq',normN_mul,norm_mul,div_mul_div_comm,one_mul]

theorem weighted_mass_bottom {A : BallSupply K} {L X : ℝ} (hL : 0 < L)
    (u : ℕ) (b : 𝓞 K → ℝ) :
    ∑ x ∈ annulus K (2*L) X, ‖weightedMark (A.T (2^u)) b x‖ / ‖normN x‖ ≤
      (∑ q ∈ A.T (2^u), |b q| / ‖normN q‖) *
        harmonicMoment (annulus K (4*L) (X/((2^u : ℕ) : ℝ))) (fun _ => 1) := by
  let Q := A.T (2^u)
  let S := annulus K (2*L) X
  calc
    _ ≤ ∑ x ∈ S, ∑ q ∈ Q, (if q ∣ x then |b q| else 0) / ‖normN x‖ := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
      refine Finset.sum_le_sum fun q _ => ?_
      simp only [Ideal.mem_span_singleton]
      split <;> simp
    _ ≤ _ := by
      rw [Finset.sum_comm,Finset.sum_mul]
      refine Finset.sum_le_sum fun q hq => ?_
      have hd := divisor_shift (by positivity) hL (A.bounds _ q hq).1 (A.scaled _ q hq)
        (X := X) (fun _ => |b q|) (fun _ => abs_nonneg _)
      refine hd.trans_eq ?_
      simp only [harmonicMoment,norm_one,one_pow,Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring

end SarnakK.PrimeTransfer
