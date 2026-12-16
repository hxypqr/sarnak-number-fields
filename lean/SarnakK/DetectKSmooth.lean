module

public import SarnakK.DetectKDomain

/-!
# Smoothness of unitriangular inverses and the logarithm
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke Lifting Topology
open scoped Classical BigOperators Manifold ContDiff

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}


theorem GradedChange.smooth_inverse {I : Type} [Fintype I] {w : I → ℕ}
    {T : (I → ℝ) ≃ (I → ℝ)} (h : GradedChange w T)
    (ht : ContDiff ℝ ∞ T) : ContDiff ℝ ∞ T.symm := by
  have hh (n : ℕ) : ∀ i, w i < n → ContDiff ℝ ∞ fun x => T.symm x i := by
    induction n with
    | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
    | succ n ih =>
      intro i hi
      let v (x : I → ℝ) (j : I) := if w j < w i then T.symm x j else 0
      have hv : ContDiff ℝ ∞ v := by
        apply contDiff_pi.mpr
        intro j
        by_cases hj : w j < w i
        · simpa only [v,ite_eq_left hj] using ih j (by omega)
        simp only [v,ite_eq_right hj]
        exact contDiff_const
      have he : (fun x => T.symm x i) = fun x => x i - T (v x) i := by
        funext x
        have ha := h.delta i (T.symm x) (v x) (fun j hj => (ite_eq_left hj).symm)
        rw [T.apply_symm_apply,show v x i = 0 from ite_eq_right (lt_irrefl _),sub_zero] at ha
        exact ha.symm
      rw [he]
      exact (contDiff_apply ℝ _ i).sub (contDiff_pi.mp (ht.comp hv) i)
  exact contDiff_pi.mpr fun i => hh _ _ (Nat.lt_succ_self _)

variable {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)

namespace CentralData

include A in
theorem smooth_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → X.G} (hf : ContDiff ℝ ∞ (X.coord ∘ f)) (hg : ContDiff ℝ ∞ (X.coord ∘ g)) :
    ContDiff ℝ ∞ (fun x => X.coord (f x * g x)) := by
  simpa only [Function.comp_def,Equiv.symm_apply_apply] using
    A.product_smooth.comp (hf.prodMk hg)

include A in
theorem smooth_power (n : ℕ) :
    ContDiff ℝ ∞ (fun v : X.I → ℝ => X.coord ((X.coord.symm v)^n)) := by
  induction n with
  | zero => simp only [pow_zero]; exact contDiff_const
  | succ n ih =>
    simp only [pow_succ]
    exact A.smooth_mul (f := fun v => (X.coord.symm v)^n) (g := X.coord.symm) ih
      (by rw [Equiv.self_comp_symm]; exact contDiff_id)

include A in
theorem smooth_log : ContDiff ℝ ∞ (X.logMap s) := by
  apply contDiff_pi.mpr
  intro i
  simp only [logMap,lieCoord,Interpolation.blend]
  exact ContDiff.sum fun j _ => (contDiff_pi.mp (A.smooth_power (j+1)) i).mul contDiff_const

def expChart := X.coord.symm.trans A.firstKind

theorem smooth_first : ContDiff ℝ ∞ A.expChart := by
  let F := LinearMap.toContinuousLinearMap A.firstEquiv.symm.toLinearMap
  have he : ⇑A.expChart = F ∘ X.logMap s := by
    funext v
    change A.firstEquiv.symm (A.logarithm (X.coord.symm v)) = _
    rw [A.log_eq]
    rfl
  rw [he]
  exact F.contDiff.comp A.smooth_log

theorem smooth_first_inv : ContDiff ℝ ∞ A.expChart.symm := by
  let F := LinearMap.toContinuousLinearMap A.firstEquiv.toLinearMap
  let T := X.coord.symm.trans A.logarithm
  have ht : ⇑T = X.logMap s := by
    funext v
    change A.logarithm (X.coord.symm v) = _
    rw [A.log_eq]
    rfl
  have hh : ContDiff ℝ ∞ T.symm := GradedChange.smooth_inverse (w := X.degree)
    (by rw [ht]; exact A.change_log) (by rw [ht]; exact A.smooth_log)
  exact hh.comp F.contDiff

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
