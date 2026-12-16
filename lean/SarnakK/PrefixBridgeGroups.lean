module

public import SarnakK.PrefixBridgeReplacement
public import SarnakK.PrefixBridgeLimit

/-!
# Grouping the divisor choices inside one prefix window

The observation is fixed on a cell tuple while the initial divisor
and the labels inside the cells vary. Summing the slice marks first
allows the initial weight to be truncated once per tuple.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {ι : Type} {D : PrefixBundle e ι}

structure PrefixGroup (D : PrefixBundle e ι) (s : Finset ι) (μ : Measure Y) where
  q : Ideal (𝓞 K)
  p : Ideal (𝓞 K)
  hq : q ≠ ⊥
  hp : p ≠ ⊥
  hc : IsCoprime q p
  [fq : Fintype (𝓞 K ⧸ q)]
  [fp : Fintype (𝓞 K ⧸ p)]
  G : (𝓞 K ⧸ q) → ℝ
  W : (𝓞 K ⧸ q) → ℝ
  L : (𝓞 K ⧸ p) → ℝ
  keep : ∀ z, 0 ≤ W z
  le : ∀ z, W z ≤ G z
  pos : ∀ z, 0 ≤ L z
  full : (𝔼 z, G z) = 1
  mean : (𝔼 z, L z) = 1
  coeff : ℝ
  nonneg : 0 ≤ coeff
  C : TimedOrbit K → ℝ
  meas : Measurable C
  bound : ∀ y, |C y| ≤ 1
  agree : ∀ i ∈ s, D.C i = C
  transfer : ∀ᵐ y ∂μ, (∑ i ∈ s, markBase e (D.d i) (timedData K y) * D.w i y) ≤
    coeff * (G (readIdeal e q hq y.2) * L (readIdeal e p hp y.2))

variable {s : Finset ι} {μ : Measure (TimedOrbit K)} (B : PrefixGroup D s μ)
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]

def PrefixGroup.square (a : 𝓞 K) (y : Y) : ℝ :=
  (B.C (timedDilate e a y) + prediction μ 0 y)^2

def PrefixGroup.loss (a : 𝓞 K) : ℝ :=
  B.coeff * ∫ y, B.W (readIdeal e B.q B.hq y.2) *
    (B.L (readIdeal e B.p B.hp y.2) * B.square a y) ∂μ

def PrefixGroup.discard : ℝ :=
  letI := B.fq
  B.coeff * (4 * (μ.real Set.univ * (1 - 𝔼 z, B.W z)))

variable [IsFiniteMeasure μ]

theorem PrefixGroup.square_le (a : 𝓞 K) : ∀ᵐ y ∂μ, B.square a y ≤ 4 := by
  filter_upwards [prediction_bound μ 0] with y hy
  have hb : |B.C (timedDilate e a y) + prediction μ 0 y| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith only [B.bound (timedDilate e a y),hy])
  unfold square
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq (by norm_num)

theorem PrefixGroup.square_integrable (a : 𝓞 K) : Integrable (B.square a) μ := by
  let _ := timed_borel K
  have hm : Measurable (B.square a) :=
    ((B.meas.comp (continuous_timedDilate e a).measurable).add
      (prediction_measurable μ 0)).pow_const 2
  refine (integrable_const (μ := μ) (4:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [B.square_le a] with y hy
  rw [Real.norm_of_nonneg (show 0 ≤ B.square a y from sq_nonneg _)]
  exact hy

set_option maxHeartbeats 1200000 in
theorem PrefixGroup.fibre_le (a : 𝓞 K) (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ) :
    (∑ i ∈ s, ∫ y, D.windowError a μ i y ∂μ) ≤ B.loss a + B.discard := by
  let _ := B.fq
  let _ := B.fp
  have hr := h.replace_prefix hs B.hq B.hp B.hc B.G B.W B.L B.le B.pos B.full B.mean
    (B.square a) (B.square_integrable a) (B.square_le a)
  unfold loss discard
  rw [← mul_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr B.nonneg)
  have hi := prefix_residue_integrable e B.hq B.G
    (prefix_residue_integrable e B.hp B.L (B.square_integrable a))
  have hw (i : ι) (_ : i ∈ s) := D.window_integrable (ν := μ) a i
  rw [← integral_finsetSum _ (f := D.windowError a μ) hw,← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ (f := D.windowError a μ) hw)
    (hi.const_mul B.coeff) ?_
  filter_upwards [B.transfer] with y hy
  have hh : 0 ≤ B.square a y := sq_nonneg _
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right hy hh) (le_of_eq ?_))
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hsi => ?_
    rw [PrefixBundle.windowError,PrefixBundle.payload,B.agree i hsi,mul_assoc]
    rfl
  · change B.coeff * (_ * _) * B.square a y =
      B.coeff * (B.G (readIdeal e B.q B.hq y.2) *
        (B.L (readIdeal e B.p B.hp y.2) * B.square a y))
    rw [mul_assoc,mul_assoc]

end SarnakK.OrdinaryLaw
