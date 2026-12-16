module

public import SarnakK.SignBridgeCross

/-!
# Reading the mixed auxiliary factor from a public residue

Only the residue in a common refinement of the two lists of ideals
is used. The uniform cap is quadratic in the maximal auxiliary norm.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open PrimeTransfer
open scoped Classical BigOperators

variable {R : Type} [CommRing R] {V D I Y : Type} [Fintype I] [Fintype Y]
    (p : D → Ideal R) [∀ i, Fintype (R ⧸ p i)] (v : V → R)
    {q : Ideal R} {t : I → D} {d : Y → D}
    (ht : ∀ i, q ≤ p (t i)) (hd : ∀ j, q ≤ p (d j))
    (a : I → ℝ) (b : Y → ℝ)

def residueBand (z : R ⧸ q) : V → ℝ :=
  publicBand (fun k x => Ideal.Quotient.mk (p k) (v x)) t a
    (fun i => Ideal.Quotient.factor (ht i) z)

theorem residueBand_mk (n : R) :
    residueBand p v ht a (Ideal.Quotient.mk q n) = bandSite p v t a n := by
  simp only [residueBand,Ideal.Quotient.factor_mk,bandSite]

theorem residueBand_bound (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    {G : ℝ} (hg : 0 ≤ G) (hc : ∀ i, (Fintype.card (R ⧸ p (t i)) : ℝ) ≤ G)
    (z : R ⧸ q) (x : V) : |residueBand p v ht a z x| ≤ G+1 := by
  unfold residueBand publicBand
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, a i * (G+1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (ha i)]
      refine mul_le_mul_of_nonneg_left ?_ (ha i)
      refine (abs_sub _ _).trans ?_
      rw [abs_one,abs_of_nonneg (rowMark_nonneg _ _ _ _)]
      refine add_le_add ?_ le_rfl
      unfold rowMark
      split
      · exact hc i
      · exact hg
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

def residueProduct (z : R ⧸ q) (x : V) : ℂ :=
  ((residueBand p v ht a z x * residueBand p v hd b z x : ℝ) : ℂ)

theorem residueProduct_mk (n : R) (x : V) :
    residueProduct p v ht hd a b (Ideal.Quotient.mk q n) x =
      ((bandSite p v t a n x * bandSite p v d b n x : ℝ) : ℂ) := by
  rw [residueProduct,residueBand_mk,residueBand_mk]

theorem residueProduct_bound (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hb : ∀ j, 0 ≤ b j) (hr : ∑ j, b j = 1) {G : ℝ} (hg : 0 ≤ G)
    (hc : ∀ i, (Fintype.card (R ⧸ p (t i)) : ℝ) ≤ G)
    (hl : ∀ j, (Fintype.card (R ⧸ p (d j)) : ℝ) ≤ G)
    (z : R ⧸ q) (x : V) : ‖residueProduct p v ht hd a b z x‖ ≤ (G+1)^2 := by
  rw [residueProduct,Complex.norm_real,Real.norm_eq_abs,abs_mul,sq]
  exact mul_le_mul (residueBand_bound p v ht a ha hs hg hc z x)
    (residueBand_bound p v hd b hb hr hg hl z x) (abs_nonneg _) (by positivity)

end SarnakK.OrdinaryLaw
