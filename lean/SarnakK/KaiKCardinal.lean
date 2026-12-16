module

public import SarnakK.KaiKJordan
public import SarnakK.KaiKEntropyBasis

/-!
# Normalization by the number of points in a positive-volume region
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology MeasureTheory
open scoped Classical NumberField

variable {G X K : Type} [AddCommGroup G] [Field K] [NumberField K] {D : ℕ}
  (e : G ≃+ (Fin D → ℤ)) {Ω : Set (Fin D → ℝ)}
local notation "dK" => Module.finrank ℚ K

/-- This also applies to an empty parameter space. -/
theorem uniform_region_normalization (hΩ : Bornology.IsBounded Ω)
    (hbd : volume (frontier Ω) = 0) (hv : 0 < volume.real Ω) (u : ℝ → X → ℂ)
    (hu : Tendsto (fun R => ⨆ x, ‖u R x / ((R^D : ℝ) : ℂ)‖) atTop (𝓝 0)) :
    Tendsto (fun R => ⨆ x, ‖u R x / ((region e Ω R).card : ℂ)‖) atTop (𝓝 0) := by
  have h := hu.div (region_card_asymptotic e hΩ hbd) hv.ne'
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have hp : 0 < R^D := by positivity
  let c := ((region e Ω R).card : ℝ)
  change (⨆ x, ‖u R x / ((R^D : ℝ) : ℂ)‖) / (c/R^D) = _
  rw [div_eq_mul_inv _ (c/R^D),inv_div,Real.iSup_mul_of_nonneg
    (div_nonneg hp.le (show 0 ≤ c from Nat.cast_nonneg _))]
  refine iSup_congr fun x => ?_
  rw [norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    Complex.norm_natCast]
  exact div_mul_div_cancel₀ hp.ne'

theorem Theorem11.cardinal (h : Theorem11 K)
    (hK : Hecke.Hypothesis K) (f : Coordinates K) (W : Set (Fin dK → ℝ))
    (hb : Bornology.IsBounded W) (hbd : volume (frontier W) = 0)
    (hv : 0 < volume.real W) (w : Weight) [MetricSpace X] [CompactSpace X]
    (T : 𝓞 K → X → X) (hT : IsContinuousAction T)
    (ht : ZeroEntropy (cube f) T) (F : X → ℂ) (hf : Continuous F) :
    Tendsto (fun R => ⨆ x, ‖(∑ n ∈ region f W R, (weight w n : ℂ) * F (T n x)) /
      ((region f W R).card : ℂ)‖) atTop (𝓝 0) :=
  uniform_region_normalization f hb hbd hv
    (fun R x => ∑ n ∈ region f W R, (weight w n : ℂ) * F (T n x))
    (h hK f W hb hbd w X T hT ht F hf)

theorem Theorem12.cardinal (h : Theorem12 K)
    (hK : Hecke.Hypothesis K) (f : Coordinates K) (W : Set (Fin dK → ℝ))
    (hb : Bornology.IsBounded W) (hbd : volume (frontier W) = 0)
    (hv : 0 < volume.real W) :
    AffineChowla (region f W) (fun R => ((region f W R).card : ℝ)) := by
  intro ι s hs a b ha hd c hc w
  have hv' := Complex.ofReal_ne_zero.mpr hv.ne'
  have hC := (Complex.continuous_ofReal.tendsto _).comp (region_card_asymptotic f hb hbd)
  have ht := (h hK f W hb hbd s hs a b ha hd c hc w).div hC hv'
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have hp : ((R^dK : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [Pi.div_apply,Function.comp_apply,Complex.ofReal_div]
  rw [div_eq_mul_inv _ (_ / _),inv_div]
  exact div_mul_div_cancel₀ hp

end SarnakK
