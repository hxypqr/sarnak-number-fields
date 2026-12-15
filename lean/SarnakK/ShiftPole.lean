module

public import SarnakK.WeightedPole

/-!
# Moving the pole term of a weighted logarithmic derivative

The truncated contour calculation gives the full residue, including
the sign and the normalization from parametrizing each vertical edge.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex MeasureTheory Set Filter Topology

def poleIntegrand (p : ℂ) (w : ℂ → ℂ) (z : ℂ) : ℂ := w z * (z - p)⁻¹

theorem shift_pole {p : ℂ} {a b : ℝ} (ha : a < p.re) (hb : p.re < b)
    (w : ℂ → ℂ) (hw : Differentiable ℂ w)
    (hl : Integrable (vertical (poleIntegrand p w) a))
    (hr : Integrable (vertical (poleIntegrand p w) b))
    (E : ℝ → ℝ) (hE : Tendsto E atTop (𝓝 0))
    (hs : ∀ᶠ T in atTop, ∀ x ∈ uIcc a b,
      ‖horizontal (poleIntegrand p w) (-T) x‖ ≤ E T ∧
      ‖horizontal (poleIntegrand p w) T x‖ ≤ E T) :
    (∫ y, vertical (poleIntegrand p w) b y) =
      (∫ y, vertical (poleIntegrand p w) a y) + 2 * Real.pi * w p := by
  let g := poleIntegrand p w
  have hlo := horizontal_zero g a b (fun T => -T) E hE
    (hs.mono fun _ h x hx => (h x hx).1)
  have hup := horizontal_zero g a b (fun T => T) E hE
    (hs.mono fun _ h x hx => (h x hx).2)
  have lv := intervalIntegral_tendsto_integral (a := fun T : ℝ => -T) (b := fun T => T)
    hl tendsto_neg_atTop_atBot tendsto_id
  have rv := intervalIntegral_tendsto_integral (a := fun T : ℝ => -T) (b := fun T => T)
    hr tendsto_neg_atTop_atBot tendsto_id
  have lim := (((hlo.sub hup).add (rv.const_mul I)).sub (lv.const_mul I))
  have hrect : ∀ᶠ T : ℝ in atTop,
      (∫ x in a..b, horizontal g (-T) x) - (∫ x in a..b, horizontal g T x) +
        I * (∫ y in -T..T, vertical g b y) - I * (∫ y in -T..T, vertical g a y) =
        w p * (2 * Real.pi * I) := by
    filter_upwards [eventually_gt_atTop |p.im|] with T hT
    obtain ⟨hc,hd⟩ := abs_lt.mp hT
    exact weighted_pole_rectangle ha hb hc hd w g hw (fun _ _ => rfl)
  have he := tendsto_nhds_unique lim (tendsto_const_nhds.congr'
    (hrect.mono fun _ hT => hT.symm))
  rw [sub_self, zero_add] at he
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination he

end SarnakK.Hecke
