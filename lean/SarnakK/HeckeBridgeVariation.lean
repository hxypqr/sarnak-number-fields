module

public import SarnakK.HeckeBridgeCube

/-!
# Controlling the harmonic weight at every site of an aligned box

The constants work simultaneously at all positive integral side lengths.
The large parameter Y is the radius divided by the side length.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology OrdinaryLaw
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem mass_product (x : 𝓞 K) :
    OrdinaryLaw.mass x = ∏ v : InfinitePlace K, (v (x : K)) ^ v.mult := by
  rw [InfinitePlace.prod_eq_abs_norm,OrdinaryLaw.mass,Ideal.absNorm_span_singleton,
    ← Algebra.coe_norm_int,← Int.cast_abs,Rat.cast_intCast,← Int.natCast_natAbs,Int.cast_natCast]

theorem annular_mass {x : 𝓞 K} {L X : ℝ} (hL : 0 < L) (hX : 0 < X)
    (hx : x ∈ annulus K L X) :
    (X/L)^dK ≤ OrdinaryLaw.mass x ∧ OrdinaryLaw.mass x ≤ (L*X)^dK := by
  have he (a : ℝ) : a^dK = ∏ v : InfinitePlace K, a ^ v.mult := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  rw [mass_product,he (X/L),he (L*X)]
  constructor
  · refine Finset.prod_le_prod₀ (fun v _ => by positivity) fun v _ => ?_
    apply pow_le_pow_left₀ (by positivity)
    rw [← InfinitePlace.norm_embedding_eq]
    exact (mem_annulus.mp hx _).1
  · refine Finset.prod_le_prod₀ (fun v _ => ?_) fun v _ => ?_
    · rw [← InfinitePlace.norm_embedding_eq]
      positivity
    · rw [← InfinitePlace.norm_embedding_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_annulus.mp hx _).2 _

theorem mass_comparison {x y : 𝓞 K} {a : ℝ}
    (h : ∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ a * ‖φ (y : K)‖) :
    OrdinaryLaw.mass x ≤ a ^ dK * OrdinaryLaw.mass y := by
  rw [mass_product,mass_product,
    show a ^ dK = ∏ v : InfinitePlace K, a ^ v.mult by
      rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq],← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun v _ => ?_) fun v _ => ?_
  · rw [← InfinitePlace.norm_embedding_eq]
    positivity
  · rw [← mul_pow,← InfinitePlace.norm_embedding_eq,← InfinitePlace.norm_embedding_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h _) _

theorem mass_inv_close {x y : 𝓞 K} {δ r : ℝ}
    (hx : 0 < OrdinaryLaw.mass x) (hδ : 0 < δ) (hr : 0 < r) (hr' : r ≤ 1)
    (ha : (1+r)^dK ≤ 1+δ)
    (h : ∀ φ : K →+* ℂ, ‖φ (y : K)‖ ≤ r/2 * ‖φ (x : K)‖) :
    |(OrdinaryLaw.mass (x+y))⁻¹ - (OrdinaryLaw.mass x)⁻¹| ≤ δ * (OrdinaryLaw.mass x)⁻¹ := by
  have h₁ : OrdinaryLaw.mass (x+y) ≤ (1+δ) * OrdinaryLaw.mass x := by
    refine le_trans (mass_comparison (a := 1+r) ?_)
      (mul_le_mul_of_nonneg_right ha hx.le)
    intro φ
    simp only [RingOfIntegers.coe_eq_algebraMap,map_add]
    refine (norm_add_le _ _).trans ?_
    linarith only [h φ,norm_nonneg (φ (y : K))]
  have h₂ : OrdinaryLaw.mass x ≤ (1+δ) * OrdinaryLaw.mass (x+y) := by
    have hm : 0 ≤ OrdinaryLaw.mass (x+y) := Nat.cast_nonneg _
    refine le_trans (mass_comparison (a := 1+r) ?_)
      (mul_le_mul_of_nonneg_right ha hm)
    intro φ
    have hl := norm_sub_le (φ (x : K)+φ (y : K)) (φ (y : K))
    rw [add_sub_cancel_right] at hl
    have hm' : ‖φ (x : K)‖ ≤ 2 * ‖φ (x : K)+φ (y : K)‖ := by
      linarith only [hl,h φ,mul_le_of_le_one_left (norm_nonneg (φ (x : K))) hr']
    simp only [RingOfIntegers.coe_eq_algebraMap,map_add]
    linarith only [hl,h φ,mul_le_mul_of_nonneg_left hm' hr.le]
  have hy : 0 < OrdinaryLaw.mass (x+y) :=
    pos_of_mul_pos_right (hx.trans_le h₂) (by positivity : 0 ≤ 1+δ)
  rw [abs_le]
  constructor
  · rw [← one_div,← one_div,← div_eq_mul_one_div,← neg_div,
      le_sub_iff_add_le,← add_div,div_le_div_iff₀ hx hy]
    rcases le_total (OrdinaryLaw.mass x) (OrdinaryLaw.mass (x+y)) with hle|hle
    · linarith only [h₁,mul_le_mul_of_nonneg_left hle hδ.le]
    · linarith only [hle,mul_pos hδ hy]
  · rw [← one_div,← one_div,← div_eq_mul_one_div,sub_le_iff_le_add,← add_div,div_le_div_iff₀ hy hx]
    linarith only [h₂]

omit [NumberField K] in
theorem radial_shift (h : ℕ) (y : 𝓞 K) (φ : K →+* ℂ) :
    ‖φ (((h : 𝓞 K)*y : 𝓞 K) : K)‖ = (h : ℝ) * ‖φ (y : K)‖ := by
  simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_natCast,norm_mul,Complex.norm_natCast]

theorem grid_variation (e : Coordinates K) {L δ : ℝ} (hL : 1 < L) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ h : ℕ, 0 < h → ∀ y ∈ annulus K (2*L) Y, ∀ v ∈ cube e h,
      |(OrdinaryLaw.mass ((h : 𝓞 K)*y+v))⁻¹ - (OrdinaryLaw.mass ((h : 𝓞 K)*y))⁻¹| ≤
        δ * (OrdinaryLaw.mass ((h : 𝓞 K)*y))⁻¹ := by
  obtain ⟨B,hB,hcap⟩ := cube_embedding_cap e
  have hl := zero_lt_one.trans hL
  have ht : Tendsto (fun r : ℝ => (1+r)^dK) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun r : ℝ => (1+r)^dK) := by fun_prop
    have tc := hc.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
    simp only [add_zero,one_pow] at tc
    exact tc
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 ∧ (1+r)^dK < 1+δ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
      ht.eventually (gt_mem_nhds (show 1 < 1+δ by linarith))] with r h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨r,hr,hr',ha⟩ := he.exists
  filter_upwards [eventually_ge_atTop (4*L*B/r),eventually_gt_atTop (0 : ℝ)] with Y hY hY'
  intro h hh y hy v hv
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hm : (Y/(2*L))^dK ≤ OrdinaryLaw.mass y := (annular_mass (by positivity) hY' hy).1
  have hp : 0 < OrdinaryLaw.mass ((h : 𝓞 K)*y) := by
    rw [mass_mul]
    exact mul_pos (mass_pos (Nat.cast_ne_zero.mpr hh.ne')) (lt_of_lt_of_le (by positivity) hm)
  refine mass_inv_close hp hδ hr (le_of_lt hr') (le_of_lt ha) ?_
  intro φ
  rw [radial_shift]
  refine (hcap h v hv φ).trans ?_
  have hb : B ≤ r/2 * (Y/(2*L)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 2*L)]
    linarith only [(div_le_iff₀ hr).mp hY]
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left
    (mem_annulus.mp hy φ).1 (by positivity))) hh'.le).trans_eq (mul_comm _ _)

theorem grid_covers (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∀ᶠ Y : ℝ in atTop, ∀ h : ℕ, 0 < h → ∀ n ∈ annulus K L (h*Y),
      ∃ y : ↥(annulus K (2*L) Y), ∃ v : ↥(cube e h), (h : 𝓞 K)*y.val + v.val = n := by
  obtain ⟨B,hB,hcap⟩ := cube_embedding_cap e
  have hl := zero_lt_one.trans hL
  filter_upwards [eventually_ge_atTop (B*(2*L)),eventually_gt_atTop (0 : ℝ)] with Y hY hY'
  intro h hh n hn
  obtain ⟨y,v,rfl⟩ := split_cube e hh n
  refine ⟨⟨y,mem_annulus.mpr ?_⟩,v,rfl⟩
  intro φ
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hm := mem_annulus.mp hn φ
  have hv : ‖φ (v.val : K)‖ ≤ Y/(2*L)*h :=
    (hcap h _ v.property φ).trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity : 0 < 2*L)).mpr hY) hh'.le)
  let z := φ (((h : 𝓞 K)*y : 𝓞 K) : K)
  simp only [map_add] at hm
  change (h:ℝ)*Y/L ≤ ‖z + φ (v.val : K)‖ ∧ ‖z + φ (v.val : K)‖ ≤ L*(h*Y) at hm
  constructor
  · apply le_of_mul_le_mul_left _ hh'
    rw [← radial_shift]
    have he : (h:ℝ)*Y/L = 2*(Y/(2*L)*h) := by ring
    linarith only [hm.1,hv,he,norm_add_le z (φ (v.val : K))]
  · apply le_of_mul_le_mul_left _ hh'
    rw [← radial_shift]
    have hu := norm_sub_le (z + φ (v.val : K)) (φ (v.val : K))
    rw [add_sub_cancel_right] at hu
    have hu' : Y/(2*L) ≤ L*Y := (div_le_self hY'.le (by linarith : 1 ≤ 2*L)).trans
      (le_mul_of_one_le_left hY'.le hL.le)
    linarith only [hm.2,hv,hu,mul_le_mul_of_nonneg_right hu' hh'.le]

end SarnakK.PrimeTransfer
