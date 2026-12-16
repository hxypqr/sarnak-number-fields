module

public import SarnakK.PlaneKCompact
public import SarnakK.RaisingBridgeInterpolation

/-!
# Derivative bounds for pullbacks from the unit cube

Bounded-degree polynomials are reconstructed on a fixed interpolation
grid. The parameters are the sampled values divided by the uniform bound.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped Classical BigOperators ContDiff
variable {ι : Type} [Fintype ι] {f g : (ι → ℝ) → ℝ}
open MvPolynomial PrimeTransfer.ArchPeriod

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : E → (ι → ℝ) → (ι → ℝ)}

theorem bounded_pullback (hΦ : ContDiff ℝ ∞ (Function.uncurry Φ)) (L : ℝ) (s d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a, ‖a‖ ≤ L → ∀ P : MvPolynomial ι ℝ, P.totalDegree ≤ s →
      ∀ M : ℝ, 0 < M → (∀ x, ‖x‖ ≤ 1 → |eval x P| ≤ M) →
      ∀ i n, n ≤ d → ∀ α u, ‖u‖ ≤ L →
        |gradientJet (fun v => 2*Real.pi*eval (Φ a v) P) i n α u| ≤ C*M := by
  obtain ⟨Ω,hΩ,v,q,hv,hq⟩ := Horizontal.unit_interpolation ι s
  let F (a : E × (Ω → ℝ)) (u : ι → ℝ) :=
    2*Real.pi * ∑ j, a.2 j * eval (Φ a.1 u) (q j)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := by
    refine contDiff_const.mul (ContDiff.sum fun j _ => ?_)
    exact ((contDiff_apply ℝ (fun _ => ℝ) j).comp contDiff_fst.snd).mul
      (smooth_eval _ (hΦ.comp (contDiff_fst.fst.prodMk contDiff_snd)))
  obtain ⟨C,hC,hbound⟩ := compact_jets hF (max L 1) d
  refine ⟨C,hC,?_⟩
  intro a ha P hp M hM hb i n hn α u hu
  let b (j : Ω) := eval (v j) P / M
  have hb' : ‖b‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hM,div_le_one hM]
    exact hb _ (hv j)
  have hh := hbound (a,b) (by rw [Prod.norm_def]; exact max_le_max ha hb')
    i n hn α u (hu.trans (le_max_left _ _))
  have he : (fun w => 2*Real.pi*eval (Φ a w) P) =
      fun w => M * F (a,b) ((1:ℝ) • w) + 0 := by
    funext w
    have he' := congrArg (eval (Φ a w)) (hq P hp)
    simp only [map_sum,map_mul,eval_C] at he'
    simp only [he',F,one_smul,add_zero,mul_left_comm M (2*Real.pi),Finset.mul_sum,
      b,← mul_assoc,mul_div_cancel₀ _ hM.ne']
  have hs : ContDiff ℝ ∞ (F (a,b)) := hF.comp (contDiff_const.prodMk contDiff_id)
  rw [he,gradientJet_rescale hs,one_pow,mul_one,one_smul,abs_mul,abs_of_pos hM,mul_comm C]
  exact mul_le_mul_of_nonneg_left hh hM.le

end SarnakK.Flatten
