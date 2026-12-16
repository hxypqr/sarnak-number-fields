module

public import SarnakK.CharBridgeSeparate

/-! # Compact representatives for the Archimedean torus -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem isCompact_unitBand (K : Type) [Field K] [NumberField K] {L : ℝ} (hL : 0 < L) :
    IsCompact {x : (mixedEmbedding.mixedSpace K)ˣ | x.val ∈ mixedBand K L} := by
  rw [(Units.isOpenEmbedding_val (R:=mixedSpace K)).isEmbedding.isCompact_iff]
  suffices Units.val '' {x : (mixedSpace K)ˣ | x.val ∈ mixedBand K L} = mixedBand K L by
    rw [this]
    exact isCompact_mixedBand K L
  refine Set.Subset.antisymm (image_subset_iff.mpr fun _ h => h) (fun x hx => ?_)
  have hn : mixedEmbedding.norm x ≠ 0 :=
    ne_of_gt ((pow_pos (inv_pos.mpr hL) _).trans_le (mixedBand_norm hL hx).1)
  exact ⟨mixedUnit x hn,hx,rfl⟩

namespace ArchPeriod
variable (R : ArchPeriod K)

theorem normalize (x : Vˣ) :
    ∃ y : Vˣ, R.project y = R.project x ∧
      ∀ v, normAtPlace v y.val ∈ Ico 1 (Real.exp R.step) := by
  let z := fun v => ⌊Real.log (normAtPlace v x.val) / R.step⌋
  refine ⟨(R.cell z)⁻¹*x,?_,?_⟩
  · have h : R.project (R.cell z) = 1 :=
      (QuotientGroup.eq_one_iff (N:=R.periods) (R.cell z)).mpr ⟨z,rfl⟩
    rw [map_mul,map_inv,h,inv_one]
    exact one_mul (R.project x)
  intro v
  have h : normAtPlace v ((R.cell z)⁻¹*x).val =
      Real.exp (Real.log (normAtPlace v x.val) - (z v:ℝ)*R.step) := by
    rw [Units.val_mul,map_mul,unitPlace_inv,cell_norm,Real.exp_sub,
      Real.exp_log (unitPlace_pos x v),div_eq_inv_mul]
  rw [h,mem_Ico,Real.one_le_exp_iff,Real.exp_lt_exp]
  have h₁ : (z v : ℝ) ≤ Real.log (normAtPlace v x.val) / R.step := Int.floor_le _
  have h₂ : Real.log (normAtPlace v x.val) / R.step < (z v : ℝ) + 1 := Int.lt_floor_add_one _
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ R.pos).mp h₁),by linarith [(div_lt_iff₀ R.pos).mp h₂]⟩

theorem representatives (z : R.Torus) :
    ∃ x : Vˣ, x.val ∈ mixedBand K (Real.exp R.step) ∧ R.project x = z := by
  obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective R.periods z
  obtain ⟨x,hx,h⟩ := R.normalize y
  refine ⟨x,fun v => ⟨?_,(h v).2.le⟩,hx.trans hy⟩
  rw [← Real.exp_neg]
  exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr R.pos.le)).trans (h v).1

instance compact : CompactSpace R.Torus := by
  have h := (isCompact_unitBand K (Real.exp_pos R.step)).image (map_continuous R.project)
  have he : R.project '' {x : Vˣ | x.val ∈ mixedBand K (Real.exp R.step)} = Set.univ :=
    Set.eq_univ_of_forall R.representatives
  rw [he] at h
  exact ⟨h⟩

instance secondCountable : SecondCountableTopology R.Torus := by
  let : SecondCountableTopology Vˣ :=
    (Units.isOpenEmbedding_val (R:=V)).isEmbedding.secondCountableTopology
  have ho : IsOpenQuotientMap (QuotientGroup.mk' R.periods) :=
    ⟨QuotientGroup.mk'_surjective R.periods,QuotientGroup.continuous_mk,
      QuotientGroup.isOpenMap_coe (N:=R.periods)⟩
  exact Topology.IsOpenQuotientMap.secondCountableTopology ho

end ArchPeriod
end SarnakK.PrimeTransfer
