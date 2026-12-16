module

public import SarnakK.RecordFit

/-!
# Exchanging composite and prime weighted fits on a single block
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {V D I : Type} [Fintype V] [Fintype D] [Fintype I]

def jointWeight (w : V → ℝ) (g : V → D → ℝ) (x : V × D) : ℝ :=
  w x.1 * g x.1 x.2

def expand (D : Type) (f : V → ℝ) (x : V × D) : ℝ := f x.1

def onRow (W : V → ℝ) (k : V → I → ℝ) (i : I) (x : V) : ℝ := W x * k x i

def withMean (w : V → ℝ) (g : V → D → ℝ) (v : V) : ℝ := w v * common (g v)

theorem loss_expand [Nonempty D] (w f Y : V → ℝ) :
    loss (expand D w) (expand D f) (expand D Y) = loss w f Y := by
  unfold loss sites
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp only [expand,Fintype.expect_const]

theorem loss_jointWeight (w f Y : V → ℝ) (g : V → D → ℝ) :
    loss (jointWeight w g) (expand D f) (expand D Y) = loss (withMean w g) f Y := by
  unfold loss sites
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp only [jointWeight,expand,withMean,common,← Finset.expect_mul,← Finset.mul_expect]

theorem loss_exchange (W : V → ℝ) (k : V → I → ℝ) (g : V → D → ℝ)
    (f : D → V → ℝ) (Y : V → ℝ) :
    (𝔼 i, loss (jointWeight (onRow W k i) g) (fun x => f x.2 x.1) (expand D Y)) =
      𝔼 d, loss (withMean (onRow W g d) k) (f d) Y := by
  have he (i : I) :
      loss (jointWeight (onRow W k i) g) (fun x => f x.2 x.1) (expand D Y) =
      𝔼 d, 𝔼 x, W x * g x d * k x i * (f d x - Y x)^2 := by
    unfold loss sites
    rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
    refine Finset.expect_congr rfl fun d _ => Finset.expect_congr rfl fun x _ => ?_
    unfold jointWeight onRow expand
    ring
  simp only [he]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun d _ => ?_
  rw [Finset.expect_comm]
  simp only [loss,sites,withMean,onRow,common,← Finset.expect_mul,← Finset.mul_expect]

theorem fit_through_composites [Nonempty D]
    (w u : V → ℝ) (g : V → D → ℝ) (f a Y : V → ℝ)
    (A : D → V → ℝ) (δ : ℝ)
    (hw : ∀ v, 0 ≤ w v) (hu : ∀ v, 0 ≤ u v) (hg : ∀ v d, 0 ≤ g v d)
    (hmin : loss (jointWeight u g) (expand D f) (fun x => A x.2 x.1) ≤
      loss (jointWeight u g) (expand D a) (fun x => A x.2 x.1))
    (hchange : loss w f a ≤ 2 * loss (withMean u g) f a + δ) :
    loss w f Y ≤ 32 * (loss (withMean u g) a Y +
      loss (jointWeight u g) (fun x => A x.2 x.1) (expand D Y)) +
      2 * δ + 2 * loss w a Y := by
  have h := fit_transfer (jointWeight u g) (expand D w) (expand D f) (expand D a)
    (fun x => A x.2 x.1) (expand D Y) 2 δ
    (fun x => mul_nonneg (hu x.1) (hg x.1 x.2)) (fun x => hw x.1) (by norm_num)
    hmin (by rw [loss_expand,loss_jointWeight]; exact hchange)
  rw [loss_expand,loss_expand,loss_jointWeight,show (16:ℝ)*2 = 32 by norm_num] at h
  exact h

end SarnakK.RecordFit
