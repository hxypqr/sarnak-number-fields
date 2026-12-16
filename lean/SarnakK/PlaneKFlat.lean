module

public import SarnakK.PlaneKCircle

/-!
# Integrating the flattened gradient on a logarithmic box

The line segment is allowed to start away from the origin. This gives
a Lipschitz estimate for the residual, as required by the moving test.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {P : Jet ι ι} {d : ℕ} {B C : ℝ}
    {W : ι → ℝ} {f : (ι → ℝ) → ℝ}

def Gradient (P : Jet ι ι) (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ (u v : ι → ℝ) (t : ℝ), HasDerivAt (fun r : ℝ => f (u + r • v))
    (∑ j, P j 0 Fin.elim0 (u + t • v) * v j) t

theorem Flat.integrate (h : Flat P d B C W) (hC : 0 ≤ C) (hf : Gradient P f)
    {x y : ι → ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    |(f y - ∑ j, W j * y j) - (f x - ∑ j, W j * x j)| ≤
      (Fintype.card ι:ℝ) * C * ‖y-x‖ := by
  let v := y-x
  let g := fun t : ℝ => f (x + t • v) - t * ∑ j, W j * v j
  let a := fun t : ℝ => (∑ j, P j 0 Fin.elim0 (x + t • v) * v j) - ∑ j, W j * v j
  have hg (t : ℝ) : HasDerivAt g (a t) t := by
    have ht := (hasDerivAt_id' t).mul_const (∑ j, W j * v j)
    rw [one_mul] at ht
    exact (hf x v t).sub ht
  have ha (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
      ‖a t‖ ≤ (Fintype.card ι:ℝ) * C * ‖v‖ := by
    have hb : ‖x+t • v‖ ≤ B := by
      rw [show x+t • v = (1-t) • x + t • y by unfold v; module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le),
        Real.norm_of_nonneg ht.1]
      nlinarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2.le),
        mul_le_mul_of_nonneg_left hy ht.1]
    unfold a
    rw [← Finset.sum_sub_distrib,Real.norm_eq_abs,mul_assoc]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sub_mul,abs_mul]
    exact mul_le_mul (h.1 j _ hb) (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ _)
      (abs_nonneg _) hC
  have hm := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hg t).hasDerivWithinAt) ha
  simp only [g,one_smul,one_mul,zero_smul,zero_mul,sub_zero,add_zero,Real.norm_eq_abs] at hm
  have he : ∑ j, W j * v j = (∑ j, W j * y j) - ∑ j, W j * x j := by
    simp only [v,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [he,show x+v = y by unfold v; abel] at hm
  convert hm using 2
  ring_nf

end SarnakK.Flatten
