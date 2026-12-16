module

public import SarnakK.RaisingBridgeShapeSet

/-!
# Uniform lower volume for all bounded profiles

Round the desired vector of archimedean radii once in the integer
lattice. The translate of a coordinate cube around that point is
contained in the shaped window. The size of the cube only depends
on the common lower bound for the profile.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Frequency

theorem round_places (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ r : InfinitePlace K → ℝ, (∀ v, 0 ≤ r v) →
      ∃ x : 𝓞 K, ∀ φ : K →+* ℂ, |‖φ (x:K)‖ - r (InfinitePlace.mk φ)| ≤ C := by
  obtain ⟨C,hC⟩ := arch_round K
  refine ⟨C,?_⟩
  intro r hr
  let u : mixedEmbedding.mixedSpace K := (fun v => r v.val,fun v => (r v.val : ℂ))
  have h (v : InfinitePlace K) : mixedEmbedding.normAtPlace v u = r v := by
    rw [mixedEmbedding.normAtPlace,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk]
    split <;> simp [u,Real.norm_eq_abs,abs_of_nonneg (hr v)]
  obtain ⟨x,hx⟩ := hC u
  rw [← dist_eq_norm] at hx
  refine ⟨x,fun φ => ?_⟩
  let v := InfinitePlace.mk φ
  have he : mixedEmbedding.normAtPlace v (arch K x) = ‖φ (x:K)‖ :=
    mixedEmbedding.normAtPlace_apply v (x:K)
  have h₁ := place_norm_shift v (arch K x) u
  have h₂ := place_norm_shift v u (arch K x)
  rw [h,he,dist_comm] at h₁
  rw [h,he] at h₂
  change |‖φ (x:K)‖ - r v| ≤ C
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hx]

set_option maxHeartbeats 900000 in
theorem shape_volume (e : Coordinates K) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, ∀ {r : InfinitePlace K → ℝ} {W : ℝ},
    ProfileBound r R → 2 ≤ W → c*Y^dK ≤ ((shapeSet r R W Y).card : ℝ) := by
  obtain ⟨C,hC⟩ := round_places K
  obtain ⟨B,hB,hcap⟩ := cube_embedding_cap e
  let a := (8*B*R)⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a^dK,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4*R*C),eventually_ge_atTop (1/a),
    eventually_gt_atTop (0:ℝ)] with Y hc hy hY
  intro r W hr hw
  obtain ⟨x,hx⟩ := hC (fun v => r v * Y) (fun v => mul_nonneg (hr.pos hR v).le hY.le)
  let N := ⌈a*Y⌉₊
  have hl : a*Y ≤ N := Nat.le_ceil _
  have hu : (N : ℝ) ≤ 2*(a*Y) := by
    have h₁ := (div_le_iff₀ ha).mp hy
    have h₂ : (N:ℝ) < a*Y+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h₁,h₂]
  have hsub : (cube e N).image (fun v => x+v) ⊆ shapeSet r R W Y := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    refine (mem_shapeSet hr (by linarith) hY.le).mpr (WithinProfile.widen ?_
      (show (0:ℝ) < 2 by norm_num) hw)
    intro φ
    let t := r (InfinitePlace.mk φ)*Y
    have ht : R⁻¹*Y ≤ t := mul_le_mul_of_nonneg_right (hr _).1 hY.le
    have hb : B*(2*(a*Y)) = R⁻¹*Y/4 := by unfold a; field_simp; norm_num
    have hu' : ‖φ (v:K)‖ ≤ t/4 := (hcap N v hv φ).trans
      ((mul_le_mul_of_nonneg_left hu hB.le).trans (hb.trans_le
        (div_le_div_of_nonneg_right ht (by norm_num))))
    have hm : C ≤ t/4 := by
      refine le_trans ?_ (div_le_div_of_nonneg_right ht (by norm_num))
      rw [← div_eq_inv_mul]
      field_simp
      linarith only [hc]
    have h₁ : |‖φ (x:K)‖ - t| ≤ C := hx φ
    have h₂ := norm_sub_le (φ (x:K)+φ (v:K)) (φ (v:K))
    rw [add_sub_cancel_right] at h₂
    simp only [map_add]
    change t/2 ≤ ‖φ (x:K)+φ (v:K)‖ ∧ ‖φ (x:K)+φ (v:K)‖ ≤ 2*t
    rw [abs_le] at h₁
    constructor <;> linarith only [hm,hu',h₁,h₂,norm_add_le (φ (x:K)) (φ (v:K)),norm_nonneg (φ (v:K))]
  have hb := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (add_right_injective x),card_cube] at hb
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hl _).trans (by exact_mod_cast hb)

end SarnakK.PrimeTransfer
