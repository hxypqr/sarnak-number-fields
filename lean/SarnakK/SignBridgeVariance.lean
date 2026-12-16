module

public import SarnakK.SignBridgeCross
public import SarnakK.MarkVariance

/-!
# The diagonal bound, conditional on any public weights

The public weight may depend on the site. It suffices to control its
mean over the whole block. For reciprocal prime weights the cap d
below is exactly the inverse reciprocal mass of the band.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology PrimeTransfer RecordFit
open scoped Classical BigOperators

variable {V D I : Type} [Fintype I] [DecidableEq I]

theorem publicBand_variance {R : D → Type} [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)]
    (q : ∀ i, V → R i) (t : I → D) (a : I → ℝ) (hs : ∑ i, a i = 1)
    (ha : ∀ i, 0 ≤ a i) {d : ℝ} (hd : ∀ i, a i * Fintype.card (R (t i)) ≤ d) (x : V) :
    (𝔼 z, (publicBand q t a z x)^2) ≤ d := by
  let r := fun i => q (t i) x
  have h (z : ∀ i, R (t i)) :
      (publicBand q t a z x)^2 = (mixture a r z)^2 - 2 * mixture a r z + 1 := by
    have he : publicBand q t a z x = mixture a r z - 1 := by
      unfold publicBand mixture
      simp only [fluctuation,mul_sub,mul_one,Finset.sum_sub_distrib,hs]
      refine congrArg (· - 1) (Finset.sum_congr rfl fun i _ => ?_)
      simp only [hit,residueHit,rowMark,r,eq_comm]
    rw [he]
    ring
  simp only [h,Finset.expect_add_distrib,Finset.expect_sub_distrib,← Finset.mul_expect,
    mixture_mean a r hs,Fintype.expect_const]
  linarith only [mixture_second a r hs ha hd]

variable {R : Type} [CommRing R] [Fintype V]

theorem bandSite_variance {A : ℝ → Finset R} {W : ℝ → ℝ} (reg : RegularWindows A W)
    (p : D → Ideal R) [∀ j, Fintype (R ⧸ p j)] (v : V → R)
    (q : Ideal R) [Fintype (R ⧸ q)] (t : I → D)
    (hq : ∀ i, IsCoprime q (p (t i)))
    (hp : Pairwise (fun i j => IsCoprime (p (t i)) (p (t j))))
    (a : I → ℝ) (hs : ∑ i, a i = 1) (ha : ∀ i, 0 ≤ a i)
    {d : ℝ} (hd : ∀ i, a i * Fintype.card (R ⧸ p (t i)) ≤ d)
    (ρ : R ⧸ q → V → ℝ) (hρ : ∀ b x, 0 ≤ ρ b x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop,
      (∑ n ∈ A X, 𝔼 x, ρ (Ideal.Quotient.mk q n) x * (bandSite p v t a n x)^2) ≤
      (A X).card * ((𝔼 b, 𝔼 x, ρ b x) * d) + ε * W X := by
  let f := fun i x => Ideal.Quotient.mk (p i) (v x)
  let F := fun (b : R ⧸ q) z => 𝔼 x, ρ b x * (publicBand f t a z x)^2
  have hm : (𝔼 b, 𝔼 z, F b z) ≤ (𝔼 b, 𝔼 x, ρ b x) * d := by
    rw [Finset.expect_mul]
    refine Finset.expect_le_expect fun b _ => ?_
    unfold F
    rw [Finset.expect_comm,Finset.expect_mul]
    refine Finset.expect_le_expect fun x _ => ?_
    rw [← Finset.mul_expect]
    exact mul_le_mul_of_nonneg_left (publicBand_variance f t a hs ha hd x) (hρ b x)
  filter_upwards [periodic_envelope reg q (fun i => p (t i)) hq hp F hm he] with X hX
  exact hX _ (fun _ _ => le_rfl)

end SarnakK.OrdinaryLaw
