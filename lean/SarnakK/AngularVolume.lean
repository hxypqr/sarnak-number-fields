module

public import SarnakK.AngularHeight
public import SarnakK.CompactNet
public import SarnakK.RadialSlice

/-!
# A polynomial lower bound on the mass of an angular ball

On a compact set of representatives the inverses are uniformly bounded.
An ambient net for this set therefore gives a cover by translates of
the angular ball. The exponent is the ambient real dimension.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField MeasureTheory
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

theorem angular_representatives :
    ∃ A : Set ↥(normOne K), IsCompact A ∧ ∀ z : AngQuot K,
      ∃ u ∈ A, QuotientGroup.mk' (normUnits K).range u = z := by
  let A := (fun u : ↥(normOne K) => u.val.val) ⁻¹' closure (normLeOne K)
  have ha : IsCompact A := (normOne_closedEmbedding K).isCompact_preimage
    (isBounded_normLeOne K).isCompact_closure
  refine ⟨A,ha,fun z => ?_⟩
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (normUnits K).range z
  have hn : mixedEmbedding.norm x.val.val = 1 := x.property
  obtain ⟨e,he⟩ := exists_unit_smul_mem (ne_of_eq_of_ne hn one_ne_zero)
  let u := normUnits K e * x
  have hu : mixedEmbedding.norm u.val.val = 1 := u.property
  have hcone : u.val.val ∈ fundamentalCone K := he
  have hq : QuotientGroup.mk' (normUnits K).range (normUnits K e) = 1 :=
    (QuotientGroup.eq_one_iff (N := (normUnits K).range) _).mpr ⟨e,rfl⟩
  refine ⟨u, subset_closure (mem_normLeOne.mpr ⟨hcone,hu.le⟩), ?_⟩
  rw [show u = normUnits K e * x from rfl, map_mul, hq, one_mul, hx]

theorem angBall_cover :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∃ F : Finset (AngQuot K),
      (F.card : ℝ) ≤ B * (1 + (n : ℝ)) ^ Module.finrank ℝ (mixedSpace K) ∧
      ∀ z : AngQuot K, ∃ g ∈ F, g * z ∈ angBall K n := by
  obtain ⟨A,hA,hrep⟩ := angular_representatives K
  let v (u : ↥(normOne K)) := u.val.val
  have hv : Continuous v := Units.continuous_val.comp continuous_subtype_val
  obtain ⟨M,hM⟩ := hA.exists_bound_of_continuousOn (hv.comp continuous_inv).continuousOn
  let R := |M| + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left (abs_nonneg _)
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hi (u : ↥(normOne K)) (hu : u ∈ A) : ‖(u⁻¹).val.val‖ < R :=
    (hM u hu).trans_lt ((le_abs_self M).trans_lt (lt_add_one _))
  obtain ⟨C,hC,hnet⟩ := compact_net (hA.image hv)
  let d := Module.finrank ℝ (mixedSpace K)
  refine ⟨C * R ^ d, mul_pos hC (pow_pos hR' _),fun n => ?_⟩
  let ε := (R * (1 + (n : ℝ)))⁻¹
  have hp : 0 < R * (1 + (n : ℝ)) := by positivity
  have hε : 0 < ε := inv_pos.mpr hp
  have hε' : ε ≤ 1 := by
    unfold ε
    rw [← one_div, div_le_iff₀ hp, one_mul]
    exact hR.trans (le_mul_of_one_le_right hR'.le (by simp))
  obtain ⟨T,hT,hcard,hcover⟩ := hnet ε hε hε'
  let q := QuotientGroup.mk' (normUnits K).range
  let g (y : mixedSpace K) := q ((direction y)⁻¹)
  refine ⟨T.image g, ?_, fun z => ?_⟩
  · have hle : ((T.image g).card : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
    refine hle.trans (hcard.trans_eq ?_)
    rw [show ε⁻¹ = R * (1 + (n : ℝ)) from inv_inv _, mul_pow, ← mul_assoc]
  · obtain ⟨x,hx,hz⟩ := hrep z
    obtain ⟨y,hy,hd⟩ := hcover (v x) ⟨x,hx,rfl⟩
    obtain ⟨u,hu,rfl⟩ := hT hy
    refine ⟨g (v u),Finset.mem_image_of_mem g hy,u⁻¹ * x,?_,?_⟩
    · change ‖(u⁻¹).val.val * x.val.val - 1‖ < _
      have him : (u⁻¹).val.val * u.val.val = 1 := u.val.inv_val
      rw [← him, ← mul_sub]
      rw [dist_eq_norm] at hd
      calc
        _ ≤ ‖(u⁻¹).val.val‖ * ‖x.val.val - u.val.val‖ := norm_mul_le _ _
        _ ≤ ‖(u⁻¹).val.val‖ * ε := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
        _ < R * ε := mul_lt_mul_of_pos_right (hi u hu) hε
        _ = _ := by
          unfold ε
          rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hR'.ne', mul_one, one_div]
    · change q (u⁻¹ * x) = q ((direction u.val.val)⁻¹) * z
      rw [map_mul, direction_normOne, show q x = z from hz]

theorem angBall_volume [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]
    (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      C / (1 + (n : ℝ)) ^ Module.finrank ℝ (mixedSpace K) ≤ μ.real (angBall K n) := by
  obtain ⟨B,hB,hcover⟩ := angBall_cover K
  refine ⟨B⁻¹,inv_pos.mpr hB,fun n => ?_⟩
  obtain ⟨F,hF,hcov⟩ := hcover n
  let f (g : AngQuot K) := (fun z => g * z) ⁻¹' angBall K n
  have hu : Set.univ ⊆ ⋃ g ∈ F, f g := by
    intro z _
    obtain ⟨g,hg,hgz⟩ := hcov z
    exact Set.mem_iUnion.mpr ⟨g, Set.mem_iUnion.mpr ⟨hg,hgz⟩⟩
  have hm (g : AngQuot K) : μ.real (f g) = μ.real (angBall K n) := by
    unfold f Measure.real
    rw [measure_preimage_mul]
  have h := (measureReal_mono (μ := μ) hu).trans (measureReal_biUnion_finset_le F f)
  simp only [probReal_univ, hm, Finset.sum_const, nsmul_eq_mul] at h
  have ht := h.trans (mul_le_mul_of_nonneg_right hF measureReal_nonneg)
  rw [div_le_iff₀ (by positivity), ← one_div, div_le_iff₀ hB]
  exact ht.trans_eq (by ring)

end SarnakK.Hecke
