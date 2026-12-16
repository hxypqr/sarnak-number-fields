module

public import SarnakK.RaisingBridgeGeometry

/-!
# A dual test for row second moments

Quadratic testing avoids dividing by conditional probabilities when
passing from observed labels back to sampled states. The same test
forces zero load on rows of zero mass.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rowSecondMoment_of_tests (proj : ι → κ) (w : ι → ℝ) (m p : κ → ℝ)
    {B : ℝ} (hm : ∀ x, 0 ≤ m x * p x)
    (h : ∀ g : κ → ℝ, 2 * (∑ i, w i * g (proj i)) ≤ B + ∑ x, m x * p x * (g x)^2) :
    rowSecondMoment proj w m p B := by
  let s (x : κ) := rowLoad proj w x
  have ht (g : κ → ℝ) :
      2 * (∑ x, s x * g x) ≤ B + ∑ x, m x * p x * (g x)^2 := by
    rw [← rowLoad_sum proj w g]
    exact h g
  have hz (x : κ) (hx : m x * p x = 0) : s x = 0 := by
    by_contra hn
    have he (r : ℝ) : 2 * (s x * r) ≤ B := by
      have hh := ht (fun y => if y = x then r else 0)
      simpa [ite_pow,mul_ite,hx] using hh
    have hu := he ((B+1) / s x)
    rw [mul_div_cancel₀ _ hn] at hu
    have hpos := he 0
    linarith only [hu,hpos]
  let g (x : κ) := s x / (m x * p x)
  let E (x : κ) := m x * p x * (g x)^2
  have he (x : κ) : m x * p x * g x = s x := by
    by_cases hx : m x * p x = 0
    · rw [hx,zero_mul,hz x hx]
    exact mul_div_cancel₀ _ hx
  have he' (x : κ) : s x * g x = E x := by
    unfold E
    rw [sq,← mul_assoc,he]
  have hs := ht g
  simp only [he'] at hs
  change 2 * (∑ x, E x) ≤ B + ∑ x, E x at hs
  refine ⟨E, fun x => mul_nonneg (hm x) (sq_nonneg _), by linarith only [hs], fun x => ?_⟩
  change (s x)^2 ≤ _
  unfold E
  rw [← he x, mul_pow]
  exact le_of_eq (by ring)

variable {X Y O : Type} [Fintype X] [Fintype Y]

theorem posterior_on_state (p : X → ℝ) (a : X → Y) (o : X → O)
    (x : X) (f : Y → ℝ) :
    (∑ y, posterior p a o x y * f y) =
    ∑ t, posterior p id o x t * f (a t) := by
  have ht (t : X) : posterior p id o x t = (if o t = o x then p t else 0) / fiberMass p o x := by
    unfold posterior
    rw [Finset.sum_eq_single t]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  simp only [ht]
  unfold posterior
  simp only [Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (a t)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem posterior_state_mean (p : X → ℝ) (o : X → O) (hp : ∀ t, 0 ≤ p t) (f : X → ℝ) :
    (∑ x, p x * ∑ t, posterior p id o x t * f t) = ∑ t, p t * f t :=
  posterior_transfer p id o hp (fun _ t => f t) (fun _ _ _ => rfl)

end SarnakK.PrimeTransfer
