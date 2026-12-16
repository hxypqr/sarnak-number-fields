module

public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# One radius avoiding heavy strips at all large scales

A point at distance d contributes to an inward strip precisely
when the radius lies in an interval of prescribed length above d.
Integrating over radii followed by Borel-Cantelli makes the discarded
fraction quantitative even for unrelated finite measures.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Filter MeasureTheory
open scoped Classical ENNReal

def stripWidth (u : ℕ) : ℝ := 1/((u:ℝ)+1)^4

theorem stripWidth_pos (u : ℕ) : 0 < stripWidth u := by unfold stripWidth; positivity

variable {I : Type}

def stripMass (s : Finset I) (w d : I → ℝ) (u : ℕ) (r : ℝ) : ℝ :=
  ∑ i ∈ s, (Set.Ioo (d i) (d i+stripWidth u)).indicator (fun _ => w i) r

theorem strip_integral (s : Finset I) (w d : I → ℝ) (hw : ∀ i, 0 ≤ w i) (u : ℕ) :
    ∫⁻ r, ENNReal.ofReal (stripMass s w d u r) ∂volume =
      ENNReal.ofReal ((∑ i ∈ s, w i)*stripWidth u) := by
  let f (i : I) := (Set.Ioo (d i) (d i+stripWidth u)).indicator
    (fun _ => ENNReal.ofReal (w i))
  have he (r : ℝ) : ENNReal.ofReal (stripMass s w d u r) = ∑ i ∈ s, f i r := by
    rw [stripMass,ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      Set.indicator_nonneg (fun _ _ => hw i) _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : r ∈ Set.Ioo (d i) (d i+stripWidth u) <;> simp [f,h]
  simp only [he]
  rw [lintegral_finsetSum _ (fun _ _ => measurable_const.indicator measurableSet_Ioo)]
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg (fun i _ => hw i)),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator_const measurableSet_Ioo,Real.volume_Ioo,add_sub_cancel_left]

theorem strip_bound (s : Finset I) (w d : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i ∈ s, w i ≤ 1) (u : ℕ) :
    volume {r | 1/((u:ℝ)+1)^2 ≤ stripMass s w d u r} ≤
      ENNReal.ofReal (1/((u:ℝ)+1)^2) := by
  let a : ℝ := 1/((u:ℝ)+1)^2
  have ha : 0 < a := by unfold a; positivity
  have hmeas : Measurable (stripMass s w d u) :=
    Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator measurableSet_Ioo)
  have h := meas_ge_le_lintegral_div (μ := volume) hmeas.ennreal_ofReal.aemeasurable
    (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top
  refine (measure_mono (fun r hr => ENNReal.ofReal_le_ofReal hr)).trans (h.trans ?_)
  rw [strip_integral _ _ _ hw,← ENNReal.ofReal_div_of_pos ha]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ ha).mpr ?_)
  refine (mul_le_of_le_one_left (stripWidth_pos u).le ht).trans_eq ?_
  change stripWidth u = a*a
  unfold stripWidth a
  rw [div_mul_div_comm,one_mul,← pow_add]

theorem thin_strips (s : ℕ → Finset I) (w d : ℕ → I → ℝ)
    (hw : ∀ u i, 0 ≤ w u i) (ht : ∀ u, ∑ i ∈ s u, w u i ≤ 1) :
    ∀ᵐ r : ℝ ∂volume, ∀ᶠ u : ℕ in atTop, stripMass (s u) (w u) (d u) u r < 1/((u:ℝ)+1)^2 := by
  let bad (u : ℕ) := {r | 1/((u:ℝ)+1)^2 ≤ stripMass (s u) (w u) (d u) u r}
  have hs : Summable (fun u : ℕ => 1/((u:ℝ)+1)^2) := by
    simpa using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)))
  have hsum : ∑' u, volume (bad u) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum
      (fun u => strip_bound (s u) _ (d u) (hw u) (ht u) u)) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun u => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hsum] with r hr
  filter_upwards [hr] with u hu
  exact lt_of_not_ge hu

end SarnakK.PrimeTransfer
