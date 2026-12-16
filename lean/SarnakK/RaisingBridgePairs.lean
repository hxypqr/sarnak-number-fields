module

public import SarnakK.RaisingBridgeDiscards

/-!
# Pair comparison with a conditional product law

The index i includes both labels, both primes and the conditioning
atom. The endpoint maps forget the opposite label and prime. The base
weight w includes the probability of the conditioning atom and the two
prime weights. Zero-mass labels need no separate convention.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Real
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def productLabel (w : ι → ℝ) (l r : ι → κ) (p : κ → ℝ) (i : ι) : ℝ :=
  w i * (p (l i) * p (r i))

private theorem drop_product {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    1 - a * b ≤ (1 - a) + (1 - b) := by
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

private theorem common_loss {a b c d : ℝ} :
    c * d - min a c * min b d ≤ d * (c - min a c) + c * (d - min b d) := by
  linarith only [mul_nonneg (sub_nonneg.mpr (min_le_right a c))
    (sub_nonneg.mpr (min_le_right b d))]

set_option maxHeartbeats 1300000 in
theorem pair_comparison (l r : ι → κ) (w P L : ι → ℝ) (m p u : κ → ℝ)
    {A B C M I δ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hw : ∀ i, 0 ≤ w i) (hP : ∀ i, 0 ≤ P i)
    (hm : ∀ x, 0 ≤ m x) (hp : ∀ x, 0 ≤ p x) (hu : ∀ x, 0 ≤ u x)
    (hL : ∀ i, 0 ≤ L i) (hLA : ∀ i, L i ≤ A)
    (hac : ∀ i, 0 < P i → 0 < productLabel w l r p i)
    (hmass : ∑ i, P i = ∑ i, productLabel w l r p i)
    (hδ : ∑ x, m x * |p x - u x| ≤ δ)
    (hleft : rowSecondMoment l (fun i => L i * P i) m p B)
    (hright : rowSecondMoment r (fun i => L i * P i) m p B)
    (hauxL : ∀ x, rowLoad l (fun i => L i * w i * u (r i)) x ≤ C * m x)
    (hauxR : ∀ x, rowLoad r (fun i => L i * w i * u (l i)) x ≤ C * m x)
    (hM : ∑ i, L i * (P i + productLabel w l r u i) ≤ M)
    (hI : ∑ i, P i * log (P i / productLabel w l r p i) ≤ I) :
    ∑ i, L i * |P i - productLabel w l r u i| ≤
      (√(δ * B) + √(δ * B)) + (C * δ + C * δ) + √(M * (2 * A * I)) := by
  let d (x : κ) := retainFraction (p x) (u x)
  let a (i : ι) := d (l i) * d (r i)
  have hd (x : κ) : 0 ≤ d x ∧ d x ≤ 1 := retain_bounds (hu x)
  have hcommon (i : ι) :
      a i * productLabel w l r p i =
        w i * (min (p (l i)) (u (l i)) * min (p (r i)) (u (r i))) := by
    unfold productLabel a d
    rw [mul_left_comm, mul_mul_mul_comm (retainFraction _ _), retain_mul (hu _), retain_mul (hu _)]
  refine clipped_variation Finset.univ P (productLabel w l r p) (productLabel w l r u)
    L a hA (fun i _ => hP i)
    (fun i _ => mul_nonneg (hw i) (mul_nonneg (hp _) (hp _)))
    (fun i _ => hac i) hmass (fun i _ => hL i) (fun i _ => hLA i)
    (fun i _ => mul_nonneg (hd _).1 (hd _).1)
    (fun i _ => (mul_le_of_le_one_right (hd (l i)).1 (hd (r i)).2).trans (hd (l i)).2) ?_ ?_ ?_ hM hI
  · intro i _
    rw [hcommon]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (min_le_right _ _) (min_le_right _ _)
      (le_min (hp _) (hu _)) (hu _)) (hw i)
  · refine le_trans ?_ (add_le_add (actual_drop l _ m p u hm hu hleft hδ)
      (actual_drop r _ m p u hm hu hright hδ))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    change L i * ((1-a i) * P i) ≤
      L i * P i * (1-d (l i)) + L i * P i * (1-d (r i))
    rw [← mul_add, mul_comm (1-a i), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (drop_product (hd _).2 (hd _).2)
      (mul_nonneg (hL i) (hP i))
  · refine le_trans ?_ (add_le_add (auxiliary_drop l _ m p u hm hC hauxL hδ)
      (auxiliary_drop r _ m p u hm hC hauxR hδ))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcommon]
    unfold productLabel
    rw [← mul_sub, ← mul_assoc, mul_assoc (L i * w i), mul_assoc (L i * w i),
      ← mul_add]
    exact mul_le_mul_of_nonneg_left common_loss (mul_nonneg (hL i) (hw i))

end SarnakK.PrimeTransfer
