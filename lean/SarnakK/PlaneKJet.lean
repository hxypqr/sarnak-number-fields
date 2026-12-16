module

public import SarnakK.PlaneKFlat
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Ordered jets for a smooth scalar phase

In the order used by the flattening lemma, prepending an index differentiates
the current jet component in the direction of the corresponding coordinate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped Classical BigOperators ContDiff
variable {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ}

def axisDiff (i : ι) (f : (ι → ℝ) → ℝ) (u : ι → ℝ) : ℝ :=
  fderiv ℝ f u (Pi.single i 1)

def ordered (f : (ι → ℝ) → ℝ) : (n : ℕ) → (Fin n → ι) → (ι → ℝ) → ℝ
  | 0, _ => f
  | n+1, α => axisDiff (α 0) (ordered f n (Fin.tail α))

def gradientJet (f : (ι → ℝ) → ℝ) : Jet ι ι := fun i => ordered (axisDiff i f)

theorem smooth_axisDiff (hf : ContDiff ℝ ∞ f) (i : ι) : ContDiff ℝ ∞ (axisDiff i f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem smooth_ordered (hf : ContDiff ℝ ∞ f) (n : ℕ) (α : Fin n → ι) :
    ContDiff ℝ ∞ (ordered f n α) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [ordered]
    exact smooth_axisDiff (ih _) _

omit [Fintype ι] in
theorem ordered_cons (f : (ι → ℝ) → ℝ) (i : ι) (n : ℕ) (α : Fin n → ι) :
    ordered f (n+1) (Fin.cons i α) = axisDiff i (ordered f n α) := by
  simp [ordered]

theorem axisDiff_sum (f : (ι → ℝ) → ℝ) (u v : ι → ℝ) :
    (∑ i, axisDiff i f u * v i) = fderiv ℝ f u v := by
  have hv : (∑ i, v i • (Pi.single i 1 : ι → ℝ)) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = ∑ i, fderiv ℝ f u (v i • (Pi.single i 1 : ι → ℝ)) := by
      simp [axisDiff,smul_eq_mul,mul_comm]
    _ = _ := by rw [← map_sum,hv]

theorem axisDiff_line (hf : ContDiff ℝ ∞ f) (u v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (u + r • v))
      (∑ i, axisDiff i f (u + t • v) * v i) t := by
  have h₁ := ((hasDerivAt_id' t).smul_const v).const_add u
  rw [one_smul] at h₁
  rw [axisDiff_sum]
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h₁

theorem gradientJet_gradient (hf : ContDiff ℝ ∞ f) : Gradient (gradientJet f) f :=
  axisDiff_line hf

theorem gradientJet_along (hf : ContDiff ℝ ∞ f) (d : ℕ) : Along (gradientJet f) d := by
  intro i n _ α u t
  simpa only [gradientJet,ordered_cons,zero_add] using
    axisDiff_line (smooth_ordered (smooth_axisDiff hf i) n α) 0 u t

end SarnakK.Flatten
