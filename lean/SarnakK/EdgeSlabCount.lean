module

public import SarnakK.EdgeSlab

/-!
# Polynomial cardinality of unit radial slabs uniformly in the radial center
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K

variable (R : ArchPeriod K) [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

include μ in
set_option maxHeartbeats 1200000 in
theorem slab_count {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : ℝ), ∃ S : Finset (R.Torus →ₜ* Circle),
      (S.card:ℝ) ≤ C*(1+(n:ℝ))^dK ∧
      ∀ χ : R.Torus →ₜ* Circle, ∀ (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ),
        |t-u| ≤ 1 → χ.comp R.project = polarChar σ t → AngularQuiet σ L n → χ ∈ S := by
  obtain ⟨A,hA,h⟩ := R.shifted_count μ
  let B := 4 + 12*L + 24*(dK:ℝ)
  have hb : 0 < B := by unfold B; positivity
  refine ⟨A*B^dK,by positivity,fun n u => ?_⟩
  let r := 1/(B*(1+(n:ℝ)))
  have hr : 0 < r := by unfold r; positivity
  have hB : B ≤ B*(1+(n:ℝ)) := le_mul_of_one_le_right hb.le (by simp)
  have h₀ : r ≤ 1/4 := by
    refine one_div_le_one_div_of_le (by norm_num) (le_trans ?_ hB)
    unfold B
    linarith [Nat.cast_nonneg (α:=ℝ) dK]
  have h₁ : 12*r ≤ 1/(L*(1+(n:ℝ))) := by
    unfold r
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold B; linarith [Nat.cast_nonneg (α:=ℝ) dK])
      (by positivity)
  have h₂ : 2*(dK:ℝ)*r ≤ 1/12 := by
    unfold r
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    refine le_trans ?_ hB
    unfold B
    linarith
  obtain ⟨S,hs,hs'⟩ := h r hr (by linarith) (polarChar 1 u)
  refine ⟨S,hs.trans_eq ?_,fun χ σ t ht hc ha =>
    (hs' χ).mpr (R.slab_near ht hc ha h₀ h₁ h₂)⟩
  simp only [r,one_div,inv_inv,mul_pow,mul_assoc]

include μ in
theorem unsigned_slabs {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ × ℕ, ∃ S : Finset (R.Torus →ₜ* Circle),
      (S.card:ℝ) ≤ C*(1+(p.1:ℝ))^dK ∧
      ∀ χ : R.Torus →ₜ* Circle, ∀ (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ),
        ⌊|t|⌋₊ = p.2 → χ.comp R.project = polarChar σ t → AngularQuiet σ L p.1 → χ ∈ S := by
  obtain ⟨A,hA,h⟩ := R.slab_count μ hL
  refine ⟨A+A,by positivity,fun p => ?_⟩
  obtain ⟨S,hS,h₁⟩ := h p.1 p.2
  obtain ⟨T,hT,h₂⟩ := h p.1 (-(p.2:ℝ))
  refine ⟨S ∪ T,?_,?_⟩
  · rw [add_mul]
    refine le_trans ?_ (add_le_add hS hT)
    exact_mod_cast Finset.card_union_le S T
  intro χ σ t ht hc hs
  have h₃ := Nat.floor_le (abs_nonneg t)
  have h₄ := Nat.lt_floor_add_one |t|
  rw [ht] at h₃ h₄
  rcases le_total 0 t with hp|hp
  · rw [abs_of_nonneg hp] at h₃ h₄
    exact Finset.mem_union_left _ (h₁ χ σ t (abs_le.mpr ⟨by linarith,by linarith⟩) hc hs)
  · rw [abs_of_nonpos hp] at h₃ h₄
    exact Finset.mem_union_right _ (h₂ χ σ t (abs_le.mpr ⟨by linarith,by linarith⟩) hc hs)

end SarnakK.PrimeTransfer.ArchPeriod
