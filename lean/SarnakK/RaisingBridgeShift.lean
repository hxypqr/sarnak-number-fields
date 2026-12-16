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

theorem radial_power_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) :
    (1+r)^n ≤ 1+2^n*r := by
  induction n with
  | zero => simp [hr]
  | succ n ih =>
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 1+r) (by linarith : 1+r ≤ 2) n
    rw [pow_succ,pow_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right ht hr]

theorem radial_inverse {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    let r := (1+2^n*δ⁻¹)⁻¹
    0 < r ∧ r ≤ 1 ∧ (1+r)^n ≤ 1+δ := by
  let r := (1+2^n*δ⁻¹)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  refine ⟨hr,hr',(radial_power_bound hr.le hr' n).trans (add_le_add_right ?_ _)⟩
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  field_simp
  linarith

theorem small_radial_power (K : Type) [Field K] [NumberField K] {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (1+r)^Module.finrank ℚ K ≤ 1+δ :=
  ⟨_,radial_inverse hδ _⟩

set_option maxHeartbeats 850000 in
theorem sliding_variation_rate (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ Y : ℝ}, 0 < δ → C*(1+2^dK*δ⁻¹) ≤ Y →
      ∀ h : ℕ, 0 < h → ∀ x ∈ annulus K L (h*Y), ∀ v ∈ cube e h,
        x-v ∈ annulus K (2*L) (h*Y) ∧
        |1 - OrdinaryLaw.mass x / OrdinaryLaw.mass (x-v)| ≤ δ := by
  obtain ⟨B,hB,hcap⟩ := cube_embedding_cap e
  have hl := zero_lt_one.trans hL
  refine ⟨2*L*B,by positivity,?_⟩
  intro δ Y hδ hc
  let r := (1+2^dK*δ⁻¹)⁻¹
  obtain ⟨hr,hr',ha⟩ : 0 < r ∧ r ≤ 1 ∧ (1+r)^dK ≤ 1+δ := radial_inverse hδ _
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hc
  have hY : 2*L*B/r ≤ Y := by simpa only [r,div_inv_eq_mul] using hc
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

theorem sliding_variation (e : Coordinates K) {L δ : ℝ} (hL : 1 < L) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ h : ℕ, 0 < h →
      ∀ x ∈ annulus K L (h*Y), ∀ v ∈ cube e h,
        x-v ∈ annulus K (2*L) (h*Y) ∧
        |1 - OrdinaryLaw.mass x / OrdinaryLaw.mass (x-v)| ≤ δ := by
  obtain ⟨C,_,hc⟩ := sliding_variation_rate e hL
  filter_upwards [eventually_ge_atTop (C*(1+2^dK*δ⁻¹))] with Y hy
  exact hc hδ hy

end SarnakK.PrimeTransfer
