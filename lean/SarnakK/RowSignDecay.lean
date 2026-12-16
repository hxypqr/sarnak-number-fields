module

public import SarnakK.RowSignRealCuts

/-!
# Liouville maximal estimates descend to real clipped tests
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {S : Set (𝓞 K → ℂ)} {k l N : ℕ} {t : ℝ} {P : Finset (𝓞 K)}

theorem test_real_le (e : Coordinates K) (h : ℕ) (n : 𝓞 K) (w : 𝓞 K → ℂ) :
    testCorrelation e h n (realWord _ w) ≤ testCorrelation e h n w := by
  unfold testCorrelation
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have he : (∑ i ∈ cube e h, (weight .liouville (n+i):ℂ) * realWord _ w i) =
      (((∑ i ∈ cube e h, (weight .liouville (n+i):ℂ) * w i).re) : ℂ) := by
    rw [Complex.re_sum,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [realWord]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

theorem real_clipped_max (model : CutModel e S) (k h : ℕ) (n : 𝓞 K) :
    maximalTest e (clipped (realParts S) k) h n ≤ maximalTest e (clipped S k) h n := by
  unfold maximalTest
  refine Real.iSup_le (fun u => ?_) (Real.iSup_nonneg fun _ => by unfold testCorrelation; positivity)
  obtain ⟨g,hg,he⟩ := lift_real_cut u.property.1
  let w : AdmissibleTests (clipped S k) := ⟨g,hg,clipped_unit model.unit _ hg⟩
  rw [← he]
  refine (test_real_le e h n g).trans (le_ciSup (f := fun v : AdmissibleTests (clipped S k) =>
    testCorrelation e h n v.val) ?_ w)
  exact ⟨1,by rintro _ ⟨v,rfl⟩; exact testCorrelation_le_one _ _ _ v.val v.property.2⟩

theorem real_cut_decay (model : CutModel e S) (h : MaximalTestDecay e (clipped S)) :
    MaximalTestDecay e (clipped (realParts S)) := by
  intro k L hL H X hH hX hslow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h k L hL H X hH hX hslow) ?_ ?_
  · filter_upwards [hX.eventually (eventually_gt_atTop 0)] with j hj
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Real.iSup_nonneg
      fun _ => by unfold testCorrelation; positivity) (by positivity)
  filter_upwards [hX.eventually (eventually_gt_atTop 0)] with j hj
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ =>
    real_clipped_max model k (H j) n) (by positivity)

end SarnakK.WeightedDescent.Harmonic
