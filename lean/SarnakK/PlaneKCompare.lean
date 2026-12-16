module

public import SarnakK.PlaneKTransform
public import SarnakK.MixedKDerivative

/-!
# Derivatives of a comparison whose constant term is unrestricted
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped Classical BigOperators ContDiff
variable {ι : Type} [Fintype ι] {f g : (ι → ℝ) → ℝ}

theorem gradientJet_shifted_error (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : ι → ℝ) (c : ℝ) (i : ι) (n : ℕ) (α : Fin n → ι) (u : ι → ℝ) :
    gradientJet (fun x => f x - g (v + x) - c) i n α u =
      gradientJet f i n α u - gradientJet g i n α (v+u) := by
  have he : axisDiff i (fun x => f x - g (v + x) - c) = axisDiff i (fun x => f x - g (v + x)) := by
    funext x
    simp only [axisDiff,fderiv_sub_const]
  rw [gradientJet,he,axisDiff_translate_sub hf hg,
    ordered_translate_sub (smooth_axisDiff hf i) (smooth_axisDiff hg i)]
  rfl

theorem compare_gradients (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {v : ι → ℝ} {c M U : ℝ} {d : ℕ} (hm : 2 ≤ M) (hv : ‖v‖ + ((d:ℝ)+2)^2 ≤ U)
    (h : ∀ u, ‖u‖ ≤ ((d:ℝ)+2)^2 → |f u - g (v + u) - c| ≤ M)
    (ht : Level (gradientJet f) (d+1) U 1) (ht' : Level (gradientJet g) (d+1) U 1) :
    ∀ i n, n ≤ d → ∀ α, |gradientJet f i n α 0 - gradientJet g i n α v| ≤
      jetCost ι (d+2) * M := by
  let F := fun u => f u - g (v+u) - c
  have hF : ContDiff ℝ ∞ F :=
    (hf.sub (hg.comp (contDiff_const.add contDiff_id))).sub contDiff_const
  have htop : Level (gradientJet F) (d+1) (((d:ℝ)+2)^2) M := by
    intro i α u hu
    rw [show F = (fun u => f u - g (v+u) - c) from rfl,gradientJet_shifted_error hf hg]
    have h₁ : ‖u‖ ≤ U := by linarith [norm_nonneg v]
    have h₂ := (norm_add_le v u).trans ((add_le_add le_rfl hu).trans hv)
    exact (abs_sub _ _).trans ((add_le_add (ht i α u h₁) (ht' i α _ h₂)).trans (by linarith))
  intro i n hn α
  simpa only [F,gradientJet_shifted_error hf hg,add_zero] using
    gradient_bound hF (by linarith : 0 ≤ M) h htop i n hn α

end SarnakK.Flatten
