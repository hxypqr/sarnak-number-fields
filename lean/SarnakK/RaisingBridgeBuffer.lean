module

public import SarnakK.RaisingBridgeAnnularCover

/-!
# Arbitrarily small annular margins for a finite number of lifts

For every prescribed widening factor a greater than one, the grid is
contained in the a-fold enlargement of its address annulus. Conversely
it covers the annulus contracted by a. Both claims are uniform in the
side length once the radius in side units is sufficiently large.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem grid_margins (e : Coordinates K) {L a : ℝ} (hL : 1 < L) (ha : 1 < a) :
    ∀ᶠ Y : ℝ in atTop, ∀ h : ℕ, 0 < h →
    (∀ y : GridSet K L Y, ∀ v : ↥(cube e h),
      (h : 𝓞 K) * y.val + v.val ∈ annulus K (a*(2*L)) (h*Y)) ∧
    (∀ n ∈ annulus K (2*L/a) (h*Y), ∃ y : GridSet K L Y, ∃ v : ↥(cube e h),
      (h : 𝓞 K) * y.val + v.val = n) := by
  obtain ⟨B,hB,hcap⟩ := cube_embedding_cap e
  have hl := zero_lt_one.trans hL
  have ha₀ := zero_lt_one.trans ha
  let r := 1 - 1/a
  have hr : 0 < r := sub_pos.mpr ((div_lt_iff₀ ha₀).mpr (by simpa))
  have hr' : r ≤ a-1 := by
    unfold r
    have hdiv : (a-1)/a ≤ a-1 := div_le_self (sub_nonneg.mpr ha.le) ha.le
    rw [sub_div,div_self ha₀.ne'] at hdiv
    exact hdiv
  filter_upwards [eventually_ge_atTop (B*(2*L)/r),eventually_gt_atTop (0 : ℝ)] with Y hY hy
  intro h hh
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hB' : B ≤ r * (Y/(2*L)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 2*L),mul_comm r]
    exact (div_le_iff₀ hr).mp hY
  let lo := Y/(2*L)*h
  let hi := (2*L*Y)*h
  have hlo : 0 ≤ lo := by unfold lo; positivity
  have hi' : lo ≤ hi := mul_le_mul_of_nonneg_right
    ((div_le_self hy.le (by linarith : 1 ≤ 2*L)).trans
      (le_mul_of_one_le_left hy.le (by linarith))) hh'.le
  have hw (v : ↥(cube e h)) (φ : K →+* ℂ) :
      ‖φ (v.val : K)‖ ≤ r * lo := (hcap h v.val v.property φ).trans
    ((mul_le_mul_of_nonneg_right hB' hh'.le).trans_eq (mul_assoc _ _ _))
  have hlo' : r * lo = lo - lo / a := by unfold r; ring
  have hhi' : r * hi = hi - hi / a := by unfold r; ring
  constructor
  · intro y v
    refine mem_annulus.mpr fun φ => ?_
    let u := φ (((h : 𝓞 K)*y.val : 𝓞 K) : K)
    let w := φ (v.val : K)
    have hx : lo ≤ ‖u‖ ∧ ‖u‖ ≤ hi := by
      unfold u lo hi
      rw [radial_shift,mul_comm (h : ℝ)]
      exact ⟨mul_le_mul_of_nonneg_right (mem_annulus.mp y.property φ).1 hh'.le,
        mul_le_mul_of_nonneg_right (mem_annulus.mp y.property φ).2 hh'.le⟩
    have hsub := norm_sub_le (u+w) w
    rw [add_sub_cancel_right] at hsub
    have hw' : ‖w‖ ≤ r * lo := hw v φ
    simp only [map_add]
    change (h:ℝ)*Y/(a*(2*L)) ≤ ‖u+w‖ ∧ ‖u+w‖ ≤ a*(2*L)*(h*Y)
    rw [show (h:ℝ)*Y/(a*(2*L))=lo/a by unfold lo; ring,
      show a*(2*L)*(h*Y)=a*hi by unfold hi; ring]
    constructor
    · linarith only [hw',hx.1,hlo',hsub]
    have hu := hw'.trans (mul_le_mul hr' hi' hlo (sub_nonneg.mpr ha.le))
    linarith only [hu,hx.2,norm_add_le u w]
  intro n hn
  obtain ⟨y,v,rfl⟩ := split_cube e hh n
  refine ⟨⟨y,mem_annulus.mpr ?_⟩,v,rfl⟩
  intro φ
  let u := φ (((h : 𝓞 K)*y : 𝓞 K) : K)
  let w := φ (v.val : K)
  have hx := mem_annulus.mp hn φ
  simp only [map_add] at hx
  change (h:ℝ)*Y/(2*L/a) ≤ ‖u+w‖ ∧ ‖u+w‖ ≤ 2*L/a*(h*Y) at hx
  rw [show (h:ℝ)*Y/(2*L/a)=a*lo by unfold lo; field_simp,
    show 2*L/a*(h*Y)=hi/a by unfold hi; ring] at hx
  have hw' : ‖w‖ ≤ r * lo := hw v φ
  have hb : lo ≤ ‖u‖ ∧ ‖u‖ ≤ hi := by
    constructor
    · have hu := hw'.trans (mul_le_mul_of_nonneg_right hr' hlo)
      linarith only [hu,hx.1,norm_add_le u w]
    have hsub := norm_sub_le (u+w) w
    rw [add_sub_cancel_right] at hsub
    have hu := hw'.trans (mul_le_mul_of_nonneg_left hi' hr.le)
    linarith only [hu,hhi',hx.2,hsub]
  unfold u lo hi at hb
  rw [radial_shift,mul_comm (h:ℝ)] at hb
  exact ⟨le_of_mul_le_mul_right hb.1 hh',le_of_mul_le_mul_right hb.2 hh'⟩

end SarnakK.PrimeTransfer
