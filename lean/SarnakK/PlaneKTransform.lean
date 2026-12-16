module

public import SarnakK.PlaneKJet

/-!
# Translation, dilation and subtraction of ordered jets
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped Classical BigOperators ContDiff
variable {ι : Type} [Fintype ι] {f g : (ι → ℝ) → ℝ}

theorem axisDiff_dilate (hf : ContDiff ℝ ∞ f) (a b : ℝ) (i : ι) :
    axisDiff i (fun u => a * f (b • u)) = fun u => a*b * axisDiff i f (b • u) := by
  funext u
  have hb : HasFDerivAt (fun x : ι → ℝ => b • x)
      (b • ContinuousLinearMap.id ℝ (ι → ℝ)) u :=
    (hasFDerivAt_id u).const_smul b
  have h := (hf.differentiable (by simp) _).hasFDerivAt.comp u hb
  unfold axisDiff
  have h' := (h.const_mul a).fderiv
  simp only [Function.comp_def] at h'
  rw [h']
  simp [mul_assoc]

theorem ordered_dilate (hf : ContDiff ℝ ∞ f) (a b : ℝ) (n : ℕ) (α : Fin n → ι) :
    ordered (fun u => a * f (b • u)) n α =
      fun u => a*b^n * ordered f n α (b • u) := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    rw [ordered,ih,ordered,axisDiff_dilate (smooth_ordered hf n _)]
    simp [pow_succ,mul_assoc]

theorem gradientJet_rescale (hf : ContDiff ℝ ∞ f) (a b c : ℝ) (i : ι)
    (n : ℕ) (α : Fin n → ι) (u : ι → ℝ) :
    gradientJet (fun v => a * f (b • v) + c) i n α u =
      a*b^(n+1) * gradientJet f i n α (b • u) := by
  have h : axisDiff i (fun v => a * f (b • v) + c) = axisDiff i (fun v => a * f (b • v)) := by
    funext x
    simp only [axisDiff,fderiv_add_const]
  rw [gradientJet,h,axisDiff_dilate hf,ordered_dilate (smooth_axisDiff hf i),
    gradientJet,pow_succ']
  ring

theorem axisDiff_translate_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : ι → ℝ) (i : ι) :
    axisDiff i (fun u => f u - g (v + u)) = fun u => axisDiff i f u - axisDiff i g (v + u) := by
  funext u
  have hh := (hasFDerivAt_comp_add_left v).mpr
    (hg.differentiable (by simp) (v+u)).hasFDerivAt
  unfold axisDiff
  exact congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ => L (Pi.single i 1))
    ((hf.differentiable (by simp) u).hasFDerivAt.sub hh).fderiv

theorem ordered_translate_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : ι → ℝ) (n : ℕ) (α : Fin n → ι) :
    ordered (fun u => f u - g (v + u)) n α =
      fun u => ordered f n α u - ordered g n α (v + u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ordered,ih,axisDiff_translate_sub (smooth_ordered hf n _) (smooth_ordered hg n _)]
    rfl

theorem gradientJet_translate_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : ι → ℝ) (i : ι) (n : ℕ) (α : Fin n → ι) :
    gradientJet (fun u => f u - g (v + u)) i n α 0 =
      gradientJet f i n α 0 - gradientJet g i n α v := by
  rw [gradientJet,axisDiff_translate_sub hf hg,
    ordered_translate_sub (smooth_axisDiff hf i) (smooth_axisDiff hg i)]
  simp only [add_zero,gradientJet]

end SarnakK.Flatten
