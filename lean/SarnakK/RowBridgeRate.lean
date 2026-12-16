module

public import SarnakK.LawEntropyRate
public import SarnakK.LawEntropySlice
public import SarnakK.RowBridgeRegime

/-!
# Transferring the scheduled entropy rate to the two smaller windows
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : EntropyState e R U}
    {ξ g B M : ℝ} (D : EntropySlice A ξ)

/-- The time restriction only decreases the sampled mass. The site
compression is therefore at most the loss already charged to a slice. -/
theorem EntropySlice.card_bound (hR : Tendsto R (U : Filter ℕ) atTop) :
    (Fintype.card A.V : ℝ) ≤ ξ * Fintype.card D.state.V := by
  have hle : D.inner.law ≤ A.law := by
    rw [← D.inner.sampled.restrict A.bounded D.inside D.inner.boundary hR A.sampled]
    exact Measure.restrict_le_self
  have hm : D.inner.law.real Set.univ ≤ A.law.real Set.univ :=
    ENNReal.toReal_mono (measure_ne_top A.law _) (hle Set.univ)
  have h := (mul_le_mul_of_nonneg_right (inv_anti₀ D.inner.positive hm)
    (by positivity : 0 ≤ (Fintype.card A.V : ℝ) / Fintype.card D.inner.V)).trans D.size
  rw [mul_comm ξ] at h
  exact (div_le_iff₀ (by positivity : 0 < (Fintype.card D.inner.V : ℝ))).mp
    (le_of_mul_le_mul_left h (inv_pos.mpr A.positive))

theorem EntropySlice.low_rate (hR : Tendsto R (U : Filter ℕ) atTop)
    (h : A.Rate B g) (hs : ξ * M^6 ≤ Real.exp g) :
    max 1 D.state.cap * max 1 D.state.budget * M^6 ≤ Fintype.card D.state.V := by
  have hj : max 1 D.state.cap * max 1 D.state.budget ≤
      Fintype.card A.V * Real.exp (-g) := h.joint
  calc
    _ ≤ (ξ * Fintype.card D.state.V) * Real.exp (-g) * M^6 :=
      mul_le_mul_of_nonneg_right (hj.trans (mul_le_mul_of_nonneg_right
        (D.card_bound hR) (Real.exp_pos _).le)) (by positivity)
    _ = ξ * M^6 * (Real.exp (-g) * Fintype.card D.state.V) := by ring
    _ ≤ Real.exp g * (Real.exp (-g) * Fintype.card D.state.V) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

theorem EntropySlice.high_rate (hR : Tendsto R (U : Filter ℕ) atTop)
    (h : A.Rate B g) {H Z : ℝ} (hM : 0 ≤ M) (hZ : 0 ≤ Z) (hξ : 0 ≤ ξ)
    (hv : (Fintype.card D.state.V : ℝ) ≤ M * Z * H)
    (hs : ξ * M^2 * H^5 ≤ Real.exp g) :
    max 1 D.state.budget * H^4 * M ≤ Z := by
  have hh : max 1 D.state.budget ≤ (Fintype.card A.V : ℝ) * Real.exp (-g) := h.alphabet
  calc
    _ ≤ (ξ * (M * Z * H)) * Real.exp (-g) * H^4 * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hh.trans
        (mul_le_mul_of_nonneg_right ((D.card_bound hR).trans
          (mul_le_mul_of_nonneg_left hv hξ)) (Real.exp_pos _).le)) (by positivity)) hM
    _ = ξ * M^2 * H^5 * (Real.exp (-g) * Z) := by ring
    _ ≤ Real.exp g * (Real.exp (-g) * Z) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

end SarnakK.OrdinaryLaw
