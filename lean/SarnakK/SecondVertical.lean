module

public import SarnakK.BoundedVertical

/-!
# Replacement after squaring the column average

Fix the vertical variable and average a product of shifted words in
the horizontal variable. Squaring the modulus gives two such products.
Fixing the difference of their horizontal variables combines each pair
of equal slopes into one bounded word. The vertical discrepancy is
therefore tested at the original order, independently of that difference.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped BigOperators Classical ComplexConjugate

variable {G R ι : Type} [AddCommGroup G] [CommRing R] [Fintype R]

def columnMean (t : Finset ι) (a : ι → R) (w : ι → R → ℂ) (p : R) : ℂ :=
  𝔼 x : R, ∏ i ∈ t, w i (x + a i * p)

theorem residueMean_eq_column (t : Finset ι) (a : ι → R) (w : ι → R → ℂ) (M : R → ℂ) :
    residueMean t a w M = 𝔼 p, M p * columnMean t a w p := by
  rw [residueMean, ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  simp only [columnMean, Finset.mul_expect, slopeForm]

theorem columnMean_le_one (t : Finset ι) (a : ι → R) (w : ι → R → ℂ)
    (hw : ∀ i ∈ t, ∀ x, ‖w i x‖ ≤ 1) (p : R) :
    ‖columnMean t a w p‖ ≤ 1 := by
  unfold columnMean
  refine (avg_norm _).trans (Finset.expect_le Finset.univ_nonempty (fun x _ => ?_))
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i hi => hw i hi _)

theorem residueMean_column_sq (t : Finset ι) (a : ι → R) (w : ι → R → ℂ) (M : R → ℝ) :
    residueMean t a w (fun p => (M p : ℂ) * conj (columnMean t a w p)) =
      ((𝔼 p, M p * ‖columnMean t a w p‖ ^ 2 : ℝ) : ℂ) := by
  have hs (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [residueMean_eq_column]
  simp only [mul_assoc, hs, Fintype.expect_eq_sum_div_card, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_mul]

private def pairedWord (w : ι → R → ℂ) (d : R) (i : ι) (x : R) :=
  w i x * conj (w i (x + d))

private lemma column_pairing (t : Finset ι) (a : ι → R) (w : ι → R → ℂ) (p : R) :
    conj (columnMean t a w p) * columnMean t a w p =
      𝔼 d, columnMean t a (pairedWord w d) p := by
  let F (x : R) := ∏ i ∈ t, w i (x + a i * p)
  have hc (x : R) : conj (𝔼 y, F y) = 𝔼 d, conj (F (x+d)) := by
    have he : (𝔼 d, F (x+d)) = 𝔼 y, F y :=
      Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
    rw [← he]
    simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  change conj (𝔼 y, F y) * (𝔼 x, F x) =
    𝔼 d, 𝔼 x : R, ∏ i ∈ t, pairedWord w d i (x + a i * p)
  rw [mul_comm, Finset.expect_mul, Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [hc x, Finset.mul_expect]
  refine Finset.expect_congr rfl fun d _ => ?_
  simp only [F, map_prod, pairedWord, Finset.prod_mul_distrib, add_right_comm x d]

theorem vertical_second_replacement {A : Finset G} {ρ : G →+ R} (hA : PreservesDiff A ρ)
    (t : Finset ι) (ht : 2 ≤ t.card) (a : ι → R) (w : ι → R → ℂ)
    (hw : ∀ i ∈ t, ∀ x, ‖w i x‖ ≤ 1)
    (P M : R → ℝ) (g : G → ℝ)
    (hP : (fun x => ((P x - M x : ℝ) : ℂ)) = extendZero A ρ (fun x => (g x : ℂ))) :
    (𝔼 p, P p * ‖columnMean t a w p‖ ^ 2) ≤
      boxUniformity A t.card g + (𝔼 p, M p * ‖columnMean t a w p‖ ^ 2) := by
  let D (p : R) := ((P p - M p : ℝ) : ℂ)
  have hbox : gowersPower (t.card - 1) D ≤ boxUniformity A t.card g ^ (2 ^ t.card) := by
    unfold D
    rw [hP]
    simpa only [one_mul] using
      phased_box_bound hA t.card ht g (fun _ => 1) (fun _ _ => (one_mul _).symm)
        (fun _ => norm_one)
  have hd (d : R) : ‖residueMean t a (pairedWord w d) D‖ ≤ boxUniformity A t.card g := by
    have hw' (i : ι) (hi : i ∈ t) (x : R) : ‖pairedWord w d i x‖ ≤ 1 := by
      simp only [pairedWord, norm_mul, RCLike.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hw i hi _)).trans (hw i hi _)
    have h := vertical_von_neumann t (Finset.card_pos.mp (by omega)) a D (pairedWord w d) hw'
    by_contra! hlt
    exact (pow_lt_pow_left₀ hlt (boxUniformity_nonneg _ (by omega) _)
      (by positivity : (2 : ℕ) ^ t.card ≠ 0)).not_ge (h.trans hbox)
  have he : ((𝔼 p, (P p - M p) * ‖columnMean t a w p‖ ^ 2 : ℝ) : ℂ) =
      𝔼 d, residueMean t a (pairedWord w d) D := by
    rw [← residueMean_column_sq t a w (fun p => P p - M p)]
    simp only [residueMean_eq_column, mul_assoc, column_pairing, Finset.mul_expect, D]
    rw [Finset.expect_comm]
  have h := (avg_norm (fun d => residueMean t a (pairedWord w d) D)).trans
    (Finset.expect_le Finset.univ_nonempty (fun d _ => hd d))
  rw [← he, Complex.norm_real, Real.norm_eq_abs] at h
  simp only [sub_mul, Finset.expect_sub_distrib] at h
  exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) h)

end SarnakK
