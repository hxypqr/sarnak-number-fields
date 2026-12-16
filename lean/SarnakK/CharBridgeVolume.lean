module

public import SarnakK.CharBridgeTentShift
public import SarnakK.CompactNet

/-! # A lower bound for Haar mass at the field dimension -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open MeasureTheory

theorem mixedBand_size {B : ℝ} {x : V} (hx : x ∈ mixedBand K B) : ‖x‖ ≤ B := by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.sup'_le _ _ fun v _ => (hx v).2

namespace ArchPeriod
variable (R : ArchPeriod K)

set_option maxHeartbeats 1200000 in
theorem ball_cover :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ F : Finset R.Torus, (F.card:ℝ) ≤ C*(r⁻¹)^dK ∧
        ∀ z : R.Torus, ∃ y ∈ F, y*z ∈ R.ball r := by
  let B := Real.exp R.step
  have hb : 0 < B := Real.exp_pos _
  have hB : 1 ≤ B := Real.one_le_exp_iff.mpr R.pos.le
  let u : Vˣ → V := Units.val
  let v := Function.invFun u
  have hv : Function.LeftInverse v u := Function.leftInverse_invFun Units.val_injective
  obtain ⟨C,hC,hnet⟩ := compact_net
    ((isCompact_unitBand K hb).image (show Continuous u from Units.continuous_val))
  refine ⟨C*(2*B)^dK,by positivity,fun r hr hr' => ?_⟩
  let ε := r/(2*B)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*B)).mpr (by linarith)
  obtain ⟨S,hS,hcard,hcov⟩ := hnet ε hε hε'
  let g (x : V) := R.project (v x)⁻¹
  refine ⟨S.image g,?_,fun z => ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans (hcard.trans_eq ?_)
    rw [mixedEmbedding.finrank,show ε⁻¹ = 2*B*r⁻¹ by
      rw [show ε = r/(2*B) from rfl,inv_div,div_eq_mul_inv],mul_pow,← mul_assoc]
  obtain ⟨x,hx,rfl⟩ := R.representatives z
  obtain ⟨y,hy,hd⟩ := hcov (u x) ⟨x,hx,rfl⟩
  obtain ⟨w,hw,rfl⟩ := hS hy
  refine ⟨g (u w),Finset.mem_image_of_mem _ hy,w⁻¹*x,?_,?_⟩
  · change ‖(w⁻¹).val*x.val - 1‖ < r
    rw [← show (w⁻¹).val*w.val = 1 from w.inv_val,← mul_sub]
    rw [dist_eq_norm] at hd
    calc
      _ ≤ ‖(w⁻¹).val‖ * ‖x.val - w.val‖ := norm_mul_le _ _
      _ ≤ B*ε := mul_le_mul (mixedBand_size (mixedBand_inv hb hw)) hd (norm_nonneg _) hb.le
      _ < r := by
        have h : B*ε = r/2 := by unfold ε; field_simp
        linarith
  · unfold g
    rw [hv w,map_mul]

theorem ball_volume [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → c*r^dK ≤ μ.real (R.ball r) := by
  obtain ⟨C,hC,hcover⟩ := R.ball_cover
  refine ⟨C⁻¹,inv_pos.mpr hC,fun r hr hr' => ?_⟩
  obtain ⟨F,hF,hcov⟩ := hcover r hr hr'
  let f (g : R.Torus) := (fun x => g*x) ⁻¹' R.ball r
  have hu : Set.univ ⊆ ⋃ g ∈ F, f g := by
    intro x _
    obtain ⟨g,hg,hgx⟩ := hcov x
    exact Set.mem_iUnion.mpr ⟨g,Set.mem_iUnion.mpr ⟨hg,hgx⟩⟩
  have hm (g : R.Torus) : μ.real (f g) = μ.real (R.ball r) := by
    unfold f Measure.real
    rw [measure_preimage_mul]
  have h := (measureReal_mono (μ:=μ) hu (measure_ne_top μ _)).trans
    (measureReal_biUnion_finset_le F f)
  simp only [probReal_univ,hm,Finset.sum_const,nsmul_eq_mul] at h
  have ht := h.trans (mul_le_mul_of_nonneg_right hF measureReal_nonneg)
  rw [inv_pow] at ht
  field_simp at ht ⊢
  linarith

end ArchPeriod
end SarnakK.PrimeTransfer
