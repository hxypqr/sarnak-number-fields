module

public import SarnakK.CharBridgeFamilyDifference
public import SarnakK.CharBridgeHighAngular

/-! # A polynomial prime-profile cost for every compact smooth family -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open scoped Pointwise

namespace ProfileFamily
variable {W : ℕ → C(mixedEmbedding.mixedSpace K,ℂ)} {S : Set (mixedEmbedding.mixedSpace K)}
    (h : ProfileFamily W S)
private theorem combine {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (m n u : ℕ) :
    A * ((u:ℝ)+1)^m ≤ (A+B) * ((u:ℝ)+1)^(m+n) ∧
    B * ((u:ℝ)+1)^n ≤ (A+B) * ((u:ℝ)+1)^(m+n) := by
  have hu : 1 ≤ (u:ℝ)+1 := by simp
  exact ⟨mul_le_mul (le_add_of_nonneg_right hB)
    (pow_le_pow_right₀ hu (by omega)) (by positivity) (by positivity),
    mul_le_mul (le_add_of_nonneg_left hA)
    (pow_le_pow_right₀ hu (by omega)) (by positivity) (by positivity)⟩

include h

theorem translate {C R : ℝ} (hC : 1 ≤ C)
    (hs : ∀ z ∈ S, mixedEmbedding.norm z ≤ R) (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ m : ℕ, ∀ u : ℕ, ∀ τ : ↥(normOne K) →ₜ* Circle,
      (∀ y : ↥(normOne K), ‖((τ⁻¹) y : ℂ) - 1‖ ≤ C * ‖y.val.val - 1‖) →
      translationBound (radialProfile τ (W u) (h.compact_test u)) k (L*((u:ℝ)+1)^m) := by
  obtain ⟨A,hA,m,ha⟩ := h.difference_bound hC hs 0
  obtain ⟨B,hB,n,hb⟩ := h.difference_bound hC hs k
  refine ⟨A+B,by positivity,m+n,?_⟩
  intro u τ ht t hpos
  obtain ⟨h₁,h₂⟩ := combine hA hB m n u
  refine ⟨?_,?_⟩
  · apply le_trans _ h₁
    simpa only [Function.iterate_zero_apply,pow_zero,div_one] using
      ha u τ ht t hpos 0 1 (one_mem_angBall K 0)
  · intro j y hy
    exact (hb u τ ht t hpos j y hy).trans (div_le_div_of_nonneg_right h₂ (by positivity))

theorem profile {C r R : ℝ} (hC : 1 ≤ C) (hr : 0 < r)
    (hs : ∀ z ∈ S, mixedEmbedding.norm z ∈ Icc r R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ m : ℕ, ∀ u : ℕ, PrimeProfile (W u) (h.compact_test u)
      C (L*((u:ℝ)+1)^m) := by
  obtain ⟨F,hF,he⟩ := h.radial hr (fun z hz => (hs z hz).1) 4
  obtain ⟨A,hA,m,ha⟩ := h.translate hC (fun z hz => (hs z hz).2) (diffOrder K)
  obtain ⟨B,hB,n,hb⟩ := hF.translate hC (fun z hz => (hs z hz).2) (diffOrder K)
  refine ⟨A+B,by positivity,m+n,?_⟩
  intro u τ ht
  obtain ⟨h₁,h₂⟩ := combine hA hB m n u
  exact ⟨(ha u τ ht).mono h₁,by rw [he u τ]; exact (hb u τ ht).mono h₂⟩

end ProfileFamily
end SarnakK.Hecke