module

public import SarnakK.RaisingBridgeAnnularCover

/-!
# Variation on arbitrary sliding boxes

With the radius measured in units of the side, every displacement is
small at every infinite place. The relative estimate is expressed as
a perturbation of the test, so that it can be bounded after lowering
all the marks.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Topology

theorem small_radial_power (K : Type) [Field K] [NumberField K] {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (1+r)^Module.finrank ℚ K ≤ 1+δ := by
  have ht : Tendsto (fun r : ℝ => (1+r)^Module.finrank ℚ K) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun r : ℝ => (1+r)^Module.finrank ℚ K) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have hall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 ∧ (1+r)^Module.finrank ℚ K ≤ 1+δ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
      ht.eventually (gt_mem_nhds (show 1 < 1+δ by linarith))] with r hr hu ha
    exact ⟨hr,le_of_lt hu,le_of_lt ha⟩
  exact hall.exists

set_option maxHeartbeats 850000 in
theorem sliding_variation (e : Coordinates K) {L δ : ℝ} (hL : 1 < L) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ h : ℕ, 0 < h →
      ∀ x ∈ annulus K L (h*Y), ∀ v ∈ cube e h,
        x-v ∈ annulus K (2*L) (h*Y) ∧
        |1 - OrdinaryLaw.mass x / OrdinaryLaw.mass (x-v)| ≤ δ := by
  obtain ⟨r,hr,hr',ha⟩ := small_radial_power K hδ
  obtain ⟨B,hB,hcap⟩ := cube_embedding_cap e
  have hl := zero_lt_one.trans hL
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_ge_atTop (2*L*B/r)] with Y hy hY
  intro h hh x hx v hv
  have hh' : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have hm : 0 < OrdinaryLaw.mass x :=
    lt_of_lt_of_le (by positivity) (annular_mass hl (by positivity) hx).1
  have hsmall (φ : K →+* ℂ) : ‖φ (v : K)‖ ≤ r/2 * ‖φ (x : K)‖ := by
    have hb : B ≤ r/2 * (Y/L) := by
      rw [← mul_div_assoc,le_div_iff₀ hl]
      linarith only [(div_le_iff₀ hr).mp hY]
    refine (hcap h _ hv φ).trans ((mul_le_mul_of_nonneg_right hb hh'.le).trans ?_)
    rw [mul_assoc,show Y/L*(h:ℝ) = h*Y/L by ring]
    exact mul_le_mul_of_nonneg_left (mem_annulus.mp hx φ).1 (by positivity)
  constructor
  · refine mem_annulus.mpr fun φ => ?_
    obtain ⟨h₁,h₂⟩ := mem_annulus.mp hx φ
    have hs : ‖φ (v : K)‖ ≤ ‖φ (x : K)‖/2 := by
      linarith only [hsmall φ,mul_le_of_le_one_left (norm_nonneg (φ (x : K))) hr']
    simp only [map_sub]
    constructor
    · rw [mul_comm (2:ℝ) L,← div_div]
      linarith only [h₁,hs,norm_sub_norm_le (φ (x : K)) (φ (v : K))]
    · linarith only [h₂,hs,norm_sub_le (φ (x : K)) (φ (v : K)),norm_nonneg (φ (x : K))]
  have hd := mass_inv_close (y := -v) hm hδ hr hr' ha
    (fun φ => by simpa only [map_neg,norm_neg] using hsmall φ)
  rw [← sub_eq_add_neg,abs_sub_comm] at hd
  have ht := mul_le_mul_of_nonneg_left hd hm.le
  have hmul (z : ℝ) : OrdinaryLaw.mass x * |z| = |OrdinaryLaw.mass x * z| := by
    rw [abs_mul,abs_of_pos hm]
  rw [hmul,mul_sub,mul_inv_cancel₀ hm.ne',← div_eq_mul_inv,mul_left_comm,
    mul_inv_cancel₀ hm.ne',mul_one] at ht
  exact ht

end SarnakK.PrimeTransfer
