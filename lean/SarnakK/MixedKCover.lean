module

public import SarnakK.MixedKEdge
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# A uniform logarithmic chart covering a real coordinate window

An explicit right inverse on the coordinate basis transfers a small
real displacement to the mixed space. The corresponding ratio is
within the domain of the local logarithm.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open OrdinaryLaw

def timeSection (e : Coordinates K) : (J → ℝ) →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => ∑ i, t i • arch K (e.symm (Pi.single i 1))
      map_add' := by
        intro x y
        simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply] }

theorem timeSection_right (e : Coordinates K) (t : J → ℝ) :
    (arch_time_coordinates e).choose (timeSection e t) = t := by
  change (arch_time_coordinates e).choose (∑ i, t i • arch K (e.symm (Pi.single i 1))) = _
  rw [map_sum]
  funext j
  simp only [map_smul,(arch_time_coordinates e).choose_spec]
  simp [Finset.sum_apply,rawTime,Pi.single_apply]

def chartCover (e : Coordinates K) (L : ℝ) := 2*L*‖timeSection e‖

theorem chart_cover (e : Coordinates K) {L X H : ℝ} {x : 𝓞 K}
    (hL : 0 < L) (hX : 0 < X) (hH : 0 < H) (hx : x ∈ annulus K L X)
    (hT : chartCover e L ≤ X/H) {t : J → ℝ} (ht : ‖t-rawTime e x‖ ≤ H) :
    ∃ u, ‖u‖ ≤ chartCover e L ∧ chartTime e x (X/H) u = t := by
  let y := timeSection e (t-rawTime e x)
  let c := scaleUnit X * embedUnit x
  have hc : c.val = X⁻¹ • arch K x := scaled_embed_val hX (band_point_ne hL hX hx)
  have hc' : c.val ∈ mixedBand K L := by rw [hc,mixedBand_iff_annulus hX]; exact hx
  let w := (c⁻¹).val * (X⁻¹ • y)
  have hw : ‖w‖ ≤ L * (X⁻¹*(‖timeSection e‖*H)) := by
    refine (norm_mul_le _ _).trans (mul_le_mul (mixedBand_size (mixedBand_inv hL hc'))
      ?_ (norm_nonneg _) hL.le)
    rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hX)]
    exact mul_le_mul_of_nonneg_left (((timeSection e).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ht (norm_nonneg _))) (inv_pos.mpr hX).le
  have hw' : 2*‖w‖ ≤ chartCover e L/(X/H) := by
    refine (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    unfold chartCover
    field_simp
  have hT' : 0 < X/H := by positivity
  have hw₀ : ‖w‖ ≤ 1/2 := by linarith [(div_le_one hT').mpr hT]
  let z := Units.oneSub (-w) (by rw [norm_neg]; linarith : ‖-w‖ < 1)
  have hz : z.val = 1+w := by rw [Units.val_oneSub,sub_neg_eq_add]
  have hz' : ‖z.val-1‖ ≤ 1/2 := by rw [hz,add_sub_cancel_left]; exact hw₀
  refine ⟨(X/H) • logCoord z,?_,?_⟩
  · rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos hT',mul_comm]
    apply (le_div_iff₀ hT').mp
    apply (pi_norm_le_iff_of_nonneg ((by positivity : 0 ≤ 2*‖w‖).trans hw')).mpr
    intro j
    have h := logCoord_diff hz' (y:=1) (by simp) j
    simp only [logCoord_one,sub_zero,Units.val_one,hz,add_sub_cancel_left] at h
    rw [Real.norm_eq_abs]
    exact h.trans hw'
  have he : arch K x * w = y := by
    apply (smul_right_injective V (inv_ne_zero hX.ne'))
    change X⁻¹ • (arch K x * w) = X⁻¹ • y
    rw [← smul_mul_assoc,← hc]
    unfold w
    rw [← mul_assoc,show c.val*(c⁻¹).val = 1 from c.val_inv,one_mul]
  rw [chartTime,inv_smul_smul₀ hT'.ne',expValue_logCoord hz',hz,mul_add,mul_one,he,
    map_add,(arch_time_coordinates e).choose_spec]
  exact (congrArg (rawTime e x + ·) (timeSection_right _ _)).trans (add_sub_cancel _ _)

end SarnakK.PrimeTransfer.ArchPeriod
