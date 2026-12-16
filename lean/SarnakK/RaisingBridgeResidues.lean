module

public import SarnakK.RaisingBridgeDiscards

/-!
# Replacing the conditional residues by uniform residues

Each residue receives a probability kernel on the rows. The same
kernel is used for both laws. In particular a null residue may use
any fixed fallback row. No entropy of that row enters the bound.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Real
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem kernel_variation (proj : ι → κ) (k : ι → ℝ) (m p u : κ → ℝ)
    (hk : ∀ i, 0 ≤ k i) (h1 : ∀ x, rowLoad proj k x = 1) :
    (∑ i, m (proj i) * |p (proj i) * k i - u (proj i) * k i|) =
    ∑ x, m x * |p x - u x| := by
  rw [← show (∑ i, k i * (m (proj i) * |p (proj i) - u (proj i)|)) =
      ∑ x, m x * |p x - u x| by
    rw [rowLoad_sum proj k (fun x => m x * |p x - u x|)]
    simp only [h1, one_mul]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (hk i)]
  ring

theorem weighted_residue_variation (m p u : κ → ℝ)
    (hm : ∀ x, 0 ≤ m x) (hp : ∀ x, 0 ≤ p x) (hu : ∀ x, 0 < u x)
    (h₁ : ∑ x, m x * p x = 1) (h₂ : ∑ x, m x * u x = 1)
    {D : ℝ} (hD : ∑ x, m x * (p x * log (p x / u x)) ≤ D) :
    ∑ x, m x * |p x - u x| ≤ √(4 * D) := by
  let P (x : κ) := m x * p x
  let U (x : κ) := m x * u x
  have hab (x : κ) (_ : x ∈ (Finset.univ : Finset κ)) (hx : 0 < P x) : 0 < U x := by
    have hx' : 0 < m x := (hm x).lt_of_ne fun h => by simp [P, ← h] at hx
    exact mul_pos hx' (hu x)
  have h := weighted_variation_sq_le_kl Finset.univ P U (fun _ => 1) zero_le_one
    (fun x _ => mul_nonneg (hm x) (hp x)) (fun x _ => mul_nonneg (hm x) (hu x).le)
    hab (h₁.trans h₂.symm) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  have hkl : ∑ x, P x * log (P x / U x) ≤ D := by
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) hD
    unfold P U
    rcases (hm x).eq_or_lt with h0|h0
    · simp [← h0]
    rw [mul_div_mul_left _ _ h0.ne', mul_assoc]
  have hv (x : κ) : |P x - U x| = m x * |p x - u x| := by
    unfold P U
    rw [← mul_sub, abs_mul, abs_of_nonneg (hm x)]
  change ∑ x, P x = 1 at h₁
  change ∑ x, U x = 1 at h₂
  simp only [one_mul, mul_one, hv, Finset.sum_add_distrib, h₁, h₂] at h
  have hs : (∑ x, m x * |p x - u x|)^2 ≤ 4 * D := by linarith only [h,hkl]
  have h' := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq_eq_abs] at h'
  exact (le_abs_self _).trans h'

theorem label_variation (proj : ι → κ) (k : ι → ℝ) (m p u : κ → ℝ)
    (hk : ∀ i, 0 ≤ k i) (h1 : ∀ x, rowLoad proj k x = 1)
    (hm : ∀ x, 0 ≤ m x) (hp : ∀ x, 0 ≤ p x) (hu : ∀ x, 0 < u x)
    (h₁ : ∑ x, m x * p x = 1) (h₂ : ∑ x, m x * u x = 1)
    {D : ℝ} (hD : ∑ x, m x * (p x * log (p x / u x)) ≤ D) :
    (∑ i, m (proj i) * |p (proj i) * k i - u (proj i) * k i|) ≤ √(4 * D) := by
  rw [kernel_variation proj k m p u hk h1]
  exact weighted_residue_variation m p u hm hp hu h₁ h₂ hD

/-- Single-label moments incur one variation factor, with no maximum
overlap factor. -/
theorem variation_test (m p u f : ι → ℝ) {M δ : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hM : 0 ≤ M) (hf : ∀ i, |f i| ≤ M)
    (hd : ∑ i, m i * |p i - u i| ≤ δ) :
    |(∑ i, m i * p i * f i) - ∑ i, m i * u i * f i| ≤ M * δ := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hd hM))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hm i),
    mul_comm M]
  exact mul_le_mul_of_nonneg_left (hf i) (mul_nonneg (hm i) (abs_nonneg _))

end SarnakK.PrimeTransfer
