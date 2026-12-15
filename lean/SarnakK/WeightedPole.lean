module

public import SarnakK.PoleRectangle

/-!
# Weighted residues on finite rectangles

Subtract the value of the weight at the pole before dividing. This
keeps the removable term holomorphic throughout the rectangle and
uses the unweighted pole only on finite intervals.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex MeasureTheory Set Filter Topology

private theorem side_split (w L : ℂ → ℂ) (p : ℂ)
    (hw : Differentiable ℂ w)
    (hL : ∀ z, z ≠ p → L z = w z * (z - p)⁻¹)
    (f : ℝ → ℂ) (hf : Continuous f) (hn : ∀ x, f x ≠ p) (a b : ℝ) :
    (∫ x in a..b, L (f x)) =
      (∫ x in a..b, dslope w p (f x)) + w p * (∫ x in a..b, (f x - p)⁻¹) := by
  have hd : Differentiable ℂ (dslope w p) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (c := p) univ_mem).mpr
      hw.differentiableOn)
  have hc : Continuous fun x => w p * (f x - p)⁻¹ :=
    continuous_const.mul ((hf.sub continuous_const).inv₀ fun x => sub_ne_zero.mpr (hn x))
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (f := fun x => dslope w p (f x))
      ((hd.continuous.comp hf).intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  change L (f x) = dslope w p (f x) + w p * (f x - p)⁻¹
  rw [hL _ (hn x), dslope_of_ne w (hn x), slope, vsub_eq_sub, smul_eq_mul]
  ring

theorem weighted_pole_rectangle {p : ℂ} {a b c d : ℝ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d)
    (w L : ℂ → ℂ) (hw : Differentiable ℂ w)
    (hL : ∀ z, z ≠ p → L z = w z * (z - p)⁻¹) :
    (∫ x in a..b, horizontal L c x) - (∫ x in a..b, horizontal L d x) +
    I * (∫ y in c..d, vertical L b y) - I * (∫ y in c..d, vertical L a y) =
      w p * (2 * Real.pi * I) := by
  have hdw : Differentiable ℂ (dslope w p) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (c := p) univ_mem).mpr
      hw.differentiableOn)
  have hzero :
      (∫ x in a..b, horizontal (dslope w p) c x) - (∫ x in a..b, horizontal (dslope w p) d x) +
      I * (∫ y in c..d, vertical (dslope w p) b y) -
      I * (∫ y in c..d, vertical (dslope w p) a y) = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ ⟨a,c⟩ ⟨b,d⟩ hdw.differentiableOn
  have hh (t : ℝ) (ht : t ≠ p.im) :
      (∫ x in a..b, horizontal L t x) =
        (∫ x in a..b, horizontal (dslope w p) t x) +
          w p * (∫ x in a..b, horizontal (fun z => (z-p)⁻¹) t x) := by
    refine side_split w L p hw hL (fun x => (x : ℂ) + t * I) (by fun_prop) ?_ a b
    intro x h
    exact ht (by simpa using congrArg Complex.im h)
  have hv (t : ℝ) (ht : t ≠ p.re) :
      (∫ y in c..d, vertical L t y) =
        (∫ y in c..d, vertical (dslope w p) t y) +
          w p * (∫ y in c..d, vertical (fun z => (z-p)⁻¹) t y) := by
    refine side_split w L p hw hL (fun y => (t : ℂ) + y * I) (by fun_prop) ?_ c d
    intro y h
    exact ht (by simpa using congrArg Complex.re h)
  rw [hh _ hc.ne, hh _ hd.ne', hv _ hb.ne', hv _ ha.ne, ← pole_rectangle ha hb hc hd]
  linear_combination hzero

end SarnakK.Hecke
