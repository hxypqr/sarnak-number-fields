module

public import SarnakK.RowBridgeRate

/-!
# A common terminal word budget across all prefixes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit
open scoped Classical BigOperators

/-- H bounds the lower site counts, M is the slow scale and X=N^D
is the volume scale of the selected top prime ball. -/
def finalWordBound (M H X : ℝ) : ℝ := X / (M^2 * H^5)

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : EntropyState e R U}
    {ξ g B M H X : ℝ} (D : EntropySlice A ξ)

theorem EntropySlice.record_rate (hR : Tendsto R (U : Filter ℕ) atTop)
    (h : A.Rate B g) (hM : 0 < M) (hH : 0 < H) (hX : 0 ≤ X) (hξ : 0 ≤ ξ)
    (hv : (Fintype.card D.state.V : ℝ) ≤ M * X * H)
    (hs : ξ * M^3 * H^6 ≤ Real.exp g) :
    max 1 D.state.budget ≤ finalWordBound M H X := by
  have hh : max 1 D.state.budget ≤ (Fintype.card A.V : ℝ) * Real.exp (-g) := h.alphabet
  rw [finalWordBound,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (ξ * (M * X * H)) * Real.exp (-g) * (M^2 * H^5) :=
      mul_le_mul_of_nonneg_right (hh.trans
        (mul_le_mul_of_nonneg_right ((D.card_bound hR).trans
          (mul_le_mul_of_nonneg_left hv hξ)) (Real.exp_pos _).le)) (by positivity)
    _ = ξ * M^3 * H^6 * (Real.exp (-g) * X) := by ring
    _ ≤ Real.exp g * (Real.exp (-g) * X) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

theorem finalWordBound_charge {u : ℝ} (hm : 1 ≤ M) (hh : 1 ≤ H) (hx : 0 ≤ X)
    (hu : u ≤ finalWordBound M H X) : u * H^4 * M ≤ 2 * X := by
  have h₁ : 1 ≤ 2 * M * H := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hm) hh
  calc
    _ ≤ finalWordBound M H X * H^4 * M := by gcongr
    _ = X / (M*H) := by unfold finalWordBound; field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h₁ hx]

theorem finalWordBound_room {y : ℝ} (hm : 0 < M) (hh : 0 < H) (hx : 0 < X)
    (hy : y ≤ M) (hs : M^2 ≤ H) :
    y / H ≤ M⁻¹ ∧ (H^5 * finalWordBound M H X) * y / X ≤ M⁻¹ := by
  constructor
  · rw [← one_div,div_le_div_iff₀ hh hm,one_mul]
    exact (mul_le_mul_of_nonneg_right hy hm.le).trans ((sq _).ge.trans hs)
  · calc
      _ = y / M^2 := by unfold finalWordBound; field_simp
      _ ≤ M / M^2 := by gcongr
      _ = _ := by field_simp

end SarnakK.OrdinaryLaw
