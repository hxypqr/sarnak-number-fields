module

public import SarnakK.Hellinger

/-!
# Comparing actual pairs with an independent auxiliary law

Keep the common part of each marginal instead of using a fixed density
cutoff. The retained product is dominated by the auxiliary product.
Consequently the overlap factor in the Hellinger inequality can be
bounded using just the actual and auxiliary laws. The entropy cost is
still computed against the product of the actual marginals.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Real

def retainFraction (x y : ℝ) : ℝ := if x ≤ y then 1 else y / x

theorem retain_bounds {x y : ℝ} (hy : 0 ≤ y) :
    0 ≤ retainFraction x y ∧ retainFraction x y ≤ 1 := by
  unfold retainFraction
  split
  · exact ⟨zero_le_one, le_rfl⟩
  rename_i h
  have hx := hy.trans_lt (not_le.mp h)
  exact ⟨(div_nonneg hy hx.le), (div_le_one hx).mpr (not_le.mp h).le⟩

theorem retain_mul {x y : ℝ} (hy : 0 ≤ y) :
    retainFraction x y * x = min x y := by
  unfold retainFraction
  split
  · rename_i h
    rw [one_mul, min_eq_left h]
  rename_i h
  rw [div_mul_cancel₀ _ (hy.trans_lt (not_le.mp h)).ne', min_eq_right (not_le.mp h).le]

theorem retained_product {x y u v : ℝ} (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (retainFraction x u * retainFraction y v) * (x * y) ≤ u * v := by
  rw [mul_mul_mul_comm, retain_mul hu, retain_mul hv]
  exact mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hy hv) hu

private theorem retained_split {p q r a : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (hr : a*q ≤ r) :
    |p-r| ≤ (1-a)*p + (r-a*q) + a*|p-q| := by
  have h₁ := mul_nonneg (sub_nonneg.mpr ha') hp
  have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (p-q)) ha
  have h₃ := mul_le_mul_of_nonneg_left (neg_le_abs (p-q)) ha
  exact abs_le.mpr ⟨by linarith only [h₁,h₃], by linarith only [hr,h₂]⟩

variable {ι : Type*}

/-- The first error is measured under the actual law. The second is
the mass lost by replacing the auxiliary law by the common part. -/
theorem clipped_variation (s : Finset ι) (p q r L a : ι → ℝ) {A M I T U : ℝ}
    (hA : 0 ≤ A) (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hm : ∑ i ∈ s, p i = ∑ i ∈ s, q i)
    (hL : ∀ i ∈ s, 0 ≤ L i) (hLA : ∀ i ∈ s, L i ≤ A)
    (ha : ∀ i ∈ s, 0 ≤ a i) (ha' : ∀ i ∈ s, a i ≤ 1)
    (hr : ∀ i ∈ s, a i * q i ≤ r i)
    (hT : ∑ i ∈ s, L i * ((1-a i) * p i) ≤ T)
    (hU : ∑ i ∈ s, L i * (r i - a i * q i) ≤ U)
    (hM : ∑ i ∈ s, L i * (p i + r i) ≤ M)
    (hI : ∑ i ∈ s, p i * log (p i / q i) ≤ I) :
    ∑ i ∈ s, L i * |p i - r i| ≤ T + U + √(M * (2 * A * I)) := by
  let w (i : ι) := L i * a i
  have hw (i : ι) (hi : i ∈ s) : 0 ≤ w i := mul_nonneg (hL i hi) (ha i hi)
  have hw' (i : ι) (hi : i ∈ s) : w i ≤ A :=
    (mul_le_of_le_one_right (hL i hi) (ha' i hi)).trans (hLA i hi)
  have hb : ∑ i ∈ s, w i * (p i + q i) ≤ M := by
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) hM
    unfold w
    rw [mul_assoc, mul_add (a i)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_of_le_one_left (hp i hi) (ha' i hi)) (hr i hi)) (hL i hi)
  have hm' : 0 ≤ ∑ i ∈ s, w i * (p i + q i) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (add_nonneg (hp i hi) (hq i hi))
  have hk := hellinger_le_kl s p q hp hq hac hm
  have hk' := (Finset.sum_nonneg fun i (_ : i ∈ s) => sq_nonneg _).trans hk
  have hx : (∑ i ∈ s, w i * |p i - q i|)^2 ≤ M * (2 * A * I) :=
    (weighted_variation_sq_le_kl s p q w hA hp hq hac hm hw hw').trans
      (mul_le_mul hb (mul_le_mul_of_nonneg_left hI (by positivity))
        (by positivity) (hm'.trans hb))
  have ht := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_sq_eq_abs] at ht
  refine le_trans ?_ (add_le_add (add_le_add hT hU) ((le_abs_self _).trans ht))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := mul_le_mul_of_nonneg_left
    (retained_split (hp i hi) (ha i hi) (ha' i hi) (hr i hi)) (hL i hi)
  simpa only [w, mul_add, mul_assoc] using h

end SarnakK.PrimeTransfer
