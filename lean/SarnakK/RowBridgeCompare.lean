module

public import SarnakK.RowBridgeMixed

/-!
# The two changes of weight in the prime fitting estimate
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {V D I : Type} [Fintype V] [Fintype D] [Fintype I]

def primeTest (W : V → ℝ) (k : V → I → ℝ) (i : I) (x : V) : ℝ :=
  onRow W k i x * (1 + others (k x) i)

def fitBill (W : V → ℝ) (k F : V → I → ℝ) (Y : V → ℝ) : ℝ :=
  4 * sites W (fun x => doubleFit (k x) (F x) (Y x)) +
  2 * sites W (fun x => fit (k x) (F x) (Y x))

omit [Fintype V] in
theorem primeTest_nonneg {W : V → ℝ} {k : V → I → ℝ}
    (hW : ∀ x, 0 ≤ W x) (hk : ∀ x i, 0 ≤ k x i) (i : I) (x : V) :
    0 ≤ primeTest W k i x := by
  have h : 0 ≤ others (k x) i := by
    unfold others
    refine Finset.expect_nonneg fun j _ => ?_
    split
    · exact le_rfl
    · exact hk x j
  exact mul_nonneg (mul_nonneg (hW x) (hk x i)) (add_nonneg zero_le_one h)

theorem fitBill_le {W : V → ℝ} {k : V → I → ℝ}
    (hW : ∀ x, 0 ≤ W x) (hk : ∀ x i, 0 ≤ k x i)
    (F : V → I → ℝ) (Y : V → ℝ) :
    fitBill W k F Y ≤ 4 * (𝔼 i, loss (primeTest W k i) (fun x => F x i) Y) := by
  have he : (𝔼 i, loss (primeTest W k i) (fun x => F x i) Y) =
      sites W (fun x => doubleFit (k x) (F x) (Y x)) +
      sites W (fun x => fit (k x) (F x) (Y x)) := by
    unfold loss sites
    rw [Finset.expect_comm,← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun x _ => ?_
    dsimp only [doubleFit,fit]
    rw [Finset.mul_expect,Finset.mul_expect,← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun i _ => ?_
    unfold primeTest onRow
    ring
  have hn : 0 ≤ sites W (fun x => fit (k x) (F x) (Y x)) :=
    Finset.expect_nonneg fun x _ => mul_nonneg (hW x) (Finset.expect_nonneg fun i _ =>
      mul_nonneg (hk x i) (sq_nonneg _))
  rw [he,fitBill]
  linarith only [hn]

theorem fit_composite_bound (W : V → ℝ) (k : V → I → ℝ) (g : V → D → ℝ)
    (u a f : D → V → ℝ) (A Y : V → ℝ) (δ : D → ℝ)
    (hW : ∀ x, 0 ≤ W x) (hk : ∀ x i, 0 ≤ k x i) (hg : ∀ x d, 0 ≤ g x d)
    (hu : ∀ d x, 0 ≤ u d x)
    (hmin : ∀ d, loss (u d) (f d) A ≤ loss (u d) (a d) A)
    (hchange : ∀ d, loss (withMean (onRow W g d) k) (f d) (a d) ≤
      loss (u d) (f d) (a d) + δ d) :
    (𝔼 d, loss (withMean (onRow W g d) k) (f d) Y) ≤
      16 * ((𝔼 d, loss (u d) (a d) Y) + (𝔼 d, loss (u d) A Y)) +
      2 * (𝔼 d, δ d) + 2 * (𝔼 d, loss (withMean (onRow W g d) k) (a d) Y) := by
  have hw (d : D) (x : V) : 0 ≤ withMean (onRow W g d) k x :=
    mul_nonneg (mul_nonneg (hW x) (hg x d)) (Finset.expect_nonneg fun i _ => hk x i)
  have h := Finset.expect_le_expect (s := Finset.univ) fun d _ =>
    fit_transfer (u d) (withMean (onRow W g d) k) (f d) (a d) A Y 1 (δ d)
      (hu d) (hw d) zero_le_one (hmin d) (by rw [one_mul]; exact hchange d)
  simpa only [mul_one,Finset.expect_add_distrib,← Finset.mul_expect] using h

set_option maxHeartbeats 800000 in
theorem fit_prime_bound [Nonempty D] (W : V → ℝ) (k : V → I → ℝ) (g : V → D → ℝ)
    (f : D → V → ℝ) (b : I → V → ℝ) (F : V → I → ℝ) (Y : V → ℝ) (δ : I → ℝ)
    (hW : ∀ x, 0 ≤ W x) (hk : ∀ x i, 0 ≤ k x i) (hg : ∀ x d, 0 ≤ g x d)
    (hmin : ∀ i, loss (jointWeight (onRow W k i) g) (expand D (fun x => F x i))
        (fun x => f x.2 x.1) ≤
      loss (jointWeight (onRow W k i) g) (expand D (b i)) (fun x => f x.2 x.1))
    (hchange : ∀ i, loss (primeTest W k i) (fun x => F x i) (b i) ≤
      2 * loss (withMean (onRow W k i) g) (fun x => F x i) (b i) + δ i) :
    fitBill W k F Y ≤
      4 * (32 * ((𝔼 i, loss (withMean (onRow W k i) g) (b i) Y) +
        (𝔼 d, loss (withMean (onRow W g d) k) (f d) Y)) +
        2 * (𝔼 i, δ i) + 2 * (𝔼 i, loss (primeTest W k i) (b i) Y)) := by
  have h := Finset.expect_le_expect (s := Finset.univ) fun i _ =>
    fit_through_composites (primeTest W k i) (onRow W k i) g (fun x => F x i)
      (b i) Y f (δ i) (primeTest_nonneg hW hk i) (fun x => mul_nonneg (hW x) (hk x i))
      hg (hmin i) (hchange i)
  refine (fitBill_le hW hk F Y).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← loss_exchange W k g f Y]
  simpa only [Finset.expect_add_distrib,← Finset.mul_expect] using h


theorem anchor_mean (u : D → V → ℝ) (U A Y : V → ℝ)
    (hu : ∀ x, (𝔼 d, u d x) = U x) :
    (𝔼 d, loss (u d) A Y) = loss U A Y := by
  unfold loss sites
  rw [Finset.expect_comm]
  simp only [← Finset.expect_mul,hu]

theorem one_sided_test (w f a : V → ℝ) (g : V → D → ℝ)
    (m : V → ℝ) {δ₁ δ₂ : ℝ}
    (h₁ : loss w f a ≤ loss (withMean w g) f a + δ₁)
    (h₂ : loss (fun x => w x * m x) f a ≤ loss w f a + δ₂) :
    loss (fun x => w x * (1 + m x)) f a ≤ 2 * loss (withMean w g) f a + (2 * δ₁ + δ₂) := by
  have he : loss (fun x => w x * (1 + m x)) f a =
      loss w f a + loss (fun x => w x * m x) f a := by
    unfold loss sites
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun x _ => ?_
    ring
  rw [he]
  linarith only [h₁,h₂]

end SarnakK.RecordFit
