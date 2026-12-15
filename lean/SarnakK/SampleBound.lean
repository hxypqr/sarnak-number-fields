module

public import SarnakK.RowSample

/-!
# Uniform bound for a sampled product

Averaging the marks over the rows and then over the common residue
recovers unit mass at every site. The cube itself may be empty.
-/

@[expose] public section
namespace SarnakK.RowSample
open scoped NumberField Classical BigOperators

private lemma sample_avg_norm {Y : Type} [Fintype Y] (f : Y → ℂ) :
    ‖𝔼 y, f y‖ ≤ 𝔼 y, ‖f y‖ := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem value_bound {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {k : ℕ} {B : RowFrame e k} {n : ℕ} (d : RowSample B n) (s : Finset (𝓞 K))
    (hu : ∀ y ∈ B.T n, ‖d.u y‖ ≤ 1) (hV : ∀ z i x t, |d.V z i x t| ≤ 1) :
    ‖d.value s‖ ≤ 1 := by
  letI := B.qall n
  letI := B.inh n
  have hrow (z : B.Period n) :
      (𝔼 i, 𝔼 x, mark B n z i x) =
        𝔼 x : ↥(cube e (B.P n)), wordMark (principalRow (B.T n)) z x.val :=
    Finset.expect_comm Finset.univ Finset.univ (fun i x => mark B n z i x)
  calc
    ‖d.value s‖ ≤ 𝔼 z, 𝔼 i, 𝔼 x, mark B n z i x := by
      dsimp only [value]
      refine (sample_avg_norm _).trans (Finset.expect_le_expect fun z _ => ?_)
      refine (sample_avg_norm _).trans (Finset.expect_le_expect fun i _ => ?_)
      refine (sample_avg_norm _).trans (Finset.expect_le_expect fun x _ => ?_)
      have hm : 0 ≤ mark B n z i x := by
        unfold mark
        split <;> positivity
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm, norm_mul, norm_prod]
      refine mul_le_of_le_one_right hm ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hu i.val i.property)
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun t _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hV z i x t
    _ ≤ 1 := by
      simp only [hrow]
      rw [Finset.expect_comm]
      simp only [wordMark_mean]
      rcases isEmpty_or_nonempty ↥(cube e (B.P n)) with hx | hx
      · letI := hx
        simp [Fintype.expect_eq_sum_div_card]
      · letI := hx
        exact (Fintype.expect_const (ι := ↥(cube e (B.P n))) (1 : ℝ)).le

end SarnakK.RowSample
