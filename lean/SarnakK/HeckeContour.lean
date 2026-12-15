module

public import SarnakK.HeckeRegular

/-!
# Vertical shift of the regular part of the Mellin integral

The limit uses integrability on the two vertical lines and a uniform
bound tending to zero on the horizontal sides. The simple pole
contribution has been separated algebraically before this shift.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex MeasureTheory Set Filter Topology

def vertical (g : ℂ → ℂ) (a y : ℝ) : ℂ := g ((a : ℂ) + y * I)
def horizontal (g : ℂ → ℂ) (y x : ℝ) : ℂ := g ((x : ℂ) + y * I)

theorem horizontal_zero (g : ℂ → ℂ) (a b : ℝ) (t E : ℝ → ℝ)
    (hE : Tendsto E atTop (𝓝 0))
    (h : ∀ᶠ T in atTop, ∀ x ∈ uIcc a b, ‖horizontal g (t T) x‖ ≤ E T) :
    Tendsto (fun T => ∫ x in a..b, horizontal g (t T) x) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T => E T * |b-a|) atTop (𝓝 0) := by
    simpa using hE.mul_const |b-a|
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h, Metric.tendsto_nhds.mp hlim ε hε] with T hT hnear
  rw [dist_zero_right, Real.norm_eq_abs] at hnear
  rw [dist_zero_right]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := horizontal g (t T)) (a := a) (b := b)
    (fun x hx => hT x (uIoc_subset_uIcc hx))).trans_lt ((le_abs_self _).trans_lt hnear)

theorem shift_regular (g : ℂ → ℂ) {a b : ℝ}
    (ha : 7 / 8 < a) (hb : 7 / 8 < b)
    (hg : ∀ z : ℂ, 7 / 8 < z.re → DifferentiableAt ℂ g z)
    (hl : Integrable (vertical g a)) (hr : Integrable (vertical g b))
    (E : ℝ → ℝ) (hE : Tendsto E atTop (𝓝 0))
    (hs : ∀ᶠ T in atTop, ∀ x ∈ uIcc a b,
      ‖horizontal g (-T) x‖ ≤ E T ∧ ‖horizontal g T x‖ ≤ E T) :
    (∫ y, vertical g b y) = ∫ y, vertical g a y := by
  have hrect (T : ℝ) :
      (∫ x in a..b, horizontal g (-T) x) - (∫ x in a..b, horizontal g T x) +
        I * (∫ y in -T..T, vertical g b y) - I * (∫ y in -T..T, vertical g a y) = 0 := by
    refine Complex.integral_boundary_rect_eq_zero_of_differentiableOn g ⟨a,-T⟩ ⟨b,T⟩ ?_
    intro z hz
    have hz' : z.re ∈ uIcc a b := hz.1
    exact (hg z ((lt_min ha hb).trans_le hz'.1)).differentiableWithinAt
  have hlo := horizontal_zero g a b (fun T => -T) E hE
    (hs.mono fun _ h x hx => (h x hx).1)
  have hup := horizontal_zero g a b (fun T => T) E hE
    (hs.mono fun _ h x hx => (h x hx).2)
  have lv := intervalIntegral_tendsto_integral (a := fun T : ℝ => -T) (b := fun T => T)
    hl tendsto_neg_atTop_atBot tendsto_id
  have rv := intervalIntegral_tendsto_integral (a := fun T : ℝ => -T) (b := fun T => T)
    hr tendsto_neg_atTop_atBot tendsto_id
  have lim := (((hlo.sub hup).add (rv.const_mul I)).sub (lv.const_mul I))
  have hzero := tendsto_nhds_unique lim (tendsto_const_nhds.congr'
    (Filter.Eventually.of_forall fun T => (hrect T).symm))
  rw [sub_self, zero_add, sub_eq_zero] at hzero
  exact mul_left_cancel₀ Complex.I_ne_zero hzero

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

def Regularized.integrand (D : Regularized χ) (w : ℂ → ℂ) (s : ℂ) :=
  w s * (-logDeriv D.F s)

theorem Regularized.shift (D : Regularized χ) (w : ℂ → ℂ) (hw : Differentiable ℂ w)
    (hl : Integrable (vertical (D.integrand w) (7 / 8 + 1 / 100)))
    (hr : Integrable (vertical (D.integrand w) 2))
    (E : ℝ → ℝ) (hE : Tendsto E atTop (𝓝 0))
    (hs : ∀ᶠ T in atTop, ∀ x ∈ uIcc (7 / 8 + 1 / 100) 2,
      ‖horizontal (D.integrand w) (-T) x‖ ≤ E T ∧ ‖horizontal (D.integrand w) T x‖ ≤ E T) :
    (∫ y, vertical (D.integrand w) 2 y) =
      ∫ y, vertical (D.integrand w) (7 / 8 + 1 / 100) y :=
  shift_regular (D.integrand w) (a := 7 / 8 + 1 / 100) (b := 2) (by norm_num) (by norm_num)
    (fun z hz => (hw z).mul (D.analytic_log z hz).differentiableAt.neg) hl hr E hE hs

end SarnakK.Hecke
