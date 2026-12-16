module

public import SarnakK.CharBridgePeriod

/-! # The logarithmic quotient separates any prescribed compact band -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem mixedBand_mul {B C : ℝ} (hB : 0 < B) (hC : 0 < C) {x y : V}
    (hx : x ∈ mixedBand K B) (hy : y ∈ mixedBand K C) : x*y ∈ mixedBand K (B*C) := by
  intro v
  rw [map_mul,mul_inv]
  exact ⟨mul_le_mul (hx v).1 (hy v).1 (by positivity) (normAtPlace_nonneg _ _),
    mul_le_mul (hx v).2 (hy v).2 (normAtPlace_nonneg _ _) hB.le⟩

theorem mixedBand_inv {B : ℝ} (hB : 0 < B) {x : Vˣ} (hx : x.val ∈ mixedBand K B) :
    (x⁻¹).val ∈ mixedBand K B := by
  intro v
  rw [unitPlace_inv]
  exact ⟨(inv_le_inv₀ hB (unitPlace_pos _ _)).mpr (hx v).2,
    (inv_le_comm₀ (unitPlace_pos _ _) hB).mpr (hx v).1⟩

namespace ArchPeriod
variable (R : ArchPeriod K)

theorem only_one {x : Vˣ} (hx : x ∈ R.periods)
    (h : ∀ v, normAtPlace v x.val ∈ Ioo (Real.exp (-R.step)) (Real.exp R.step)) : x = 1 := by
  obtain ⟨z,rfl⟩ := hx
  have hz : z = 0 := by
    ext v
    specialize h v
    rw [R.cell_norm,mem_Ioo,Real.exp_lt_exp,Real.exp_lt_exp] at h
    have h₁ : -1 < (z v:ℝ) := (mul_lt_mul_iff_left₀ R.pos).mp (by linarith [h.1])
    have h₂ : (z v:ℝ) < 1 := (mul_lt_mul_iff_left₀ R.pos).mp (by linarith [h.2])
    norm_cast at h₁ h₂
    exact show z v = 0 by omega
  rw [hz,R.cell_zero]

instance discrete : DiscreteTopology R.periods := by
  let s : Set R.periods :=
    {x | ∀ v, normAtPlace v x.val.val ∈ Ioo (Real.exp (-R.step)) (Real.exp R.step)}
  have ho : IsOpen s := by
    unfold s
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun v => isOpen_Ioo.preimage ((continuous_normAtPlace v).comp
      (Units.continuous_val.comp continuous_subtype_val))
  have he : s = {1} := by
    ext x
    refine ⟨fun hx => Subtype.ext (R.only_one x.property hx),fun hx => ?_⟩
    rw [mem_singleton_iff] at hx
    subst x
    intro v
    change normAtPlace v (1:V) ∈ _
    rw [map_one,mem_Ioo,Real.exp_lt_one_iff,Real.one_lt_exp_iff]
    exact ⟨neg_neg_of_pos R.pos,R.pos⟩
  exact discreteTopology_iff_isOpen_singleton_one.mpr (he ▸ ho)

instance t2 : T2Space R.Torus := by
  let : IsClosed (R.periods : Set Vˣ) := Subgroup.isClosed_of_discreteTopology
  unfold Torus
  infer_instance

theorem project_injective {B : ℝ} (hB : 0 < B) (hR : B^2 < Real.exp R.step)
    {x y : Vˣ} (hx : x.val ∈ mixedBand K B) (hy : y.val ∈ mixedBand K B)
    (h : R.project x = R.project y) : x = y := by
  have hm : x⁻¹*y ∈ R.periods := QuotientGroup.eq.mp h
  have hs := mixedBand_mul hB hB (mixedBand_inv hB hx) hy
  have hh : x⁻¹*y = 1 := by
    apply R.only_one hm
    intro v
    rw [sq] at hR
    rw [Real.exp_neg]
    exact ⟨lt_of_lt_of_le ((inv_lt_inv₀ (Real.exp_pos _) (by positivity)).mpr hR) (hs v).1,
      lt_of_le_of_lt (hs v).2 hR⟩
  exact (inv_mul_eq_one.mp hh)

end ArchPeriod
end SarnakK.PrimeTransfer
