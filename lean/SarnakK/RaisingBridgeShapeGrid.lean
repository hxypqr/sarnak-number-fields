module

public import SarnakK.RaisingBridgeShapeSet

/-!
# Coverage on a profile grid

The block margin can be chosen independently of the profile and
the mesh, as long as every place has a common lower scale bound.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


theorem shape_grid_at (e : Coordinates K) {a R W : ℝ} (ha : 1 < a)
    (hR : 0 < R) (hW : 1 ≤ W)
    {B Y : ℝ} (hcap : ∀ h : ℕ, ∀ v ∈ cube e h, ∀ φ : K →+* ℂ, ‖φ (v : K)‖ ≤ B * h)
    (hy : 0 < Y) (hY : B*(R*W)/(1-1/a) ≤ Y) :
    ∀ {r : InfinitePlace K → ℝ}, ProfileBound r R →
      ∀ h : ℕ, 0 < h →
      (∀ j : ↥(shapeSet r R W Y), ∀ v : ↥(cube e h),
        WithinProfile r (a*W) (h*Y) ((h : 𝓞 K)*j.val + v.val)) ∧
      (∀ x, WithinProfile r (W/a) (h*Y) x → ∃ j : ↥(shapeSet r R W Y),
        ∃ v : ↥(cube e h), (h : 𝓞 K)*j.val + v.val = x) := by
  have hW' := zero_lt_one.trans_le hW
  have ha' := zero_lt_one.trans ha
  let b := 1 - 1/a
  have hb : 0 < b := sub_pos.mpr ((div_lt_iff₀ ha').mpr (by simpa))
  intro r hr h hh
  have hh' : 0 < (h : ℝ) := by positivity
  have h₁ : B ≤ b*(R⁻¹*Y/W) := by
    rw [← div_eq_inv_mul,div_div]
    field_simp
    linarith only [(div_le_iff₀ hb).mp hY]
  have h₂ (φ : K →+* ℂ) (v : ↥(cube e h)) :
      ‖φ (v.val : K)‖ ≤ b*(r (InfinitePlace.mk φ)*(h*Y)/W) := by
    have h₃ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hr (InfinitePlace.mk φ)).1 hy.le) hW'.le) hb.le
    refine (hcap h _ v.property φ).trans
      ((mul_le_mul_of_nonneg_right (h₁.trans h₃) hh'.le).trans_eq ?_)
    ring
  have hshift (x : 𝓞 K) (v : ↥(cube e h)) (φ : K →+* ℂ) :=
    shape_radius_margin ha hW (mul_nonneg (hr.pos hR (InfinitePlace.mk φ)).le
      (mul_nonneg hh'.le hy.le)) (φ (((h : 𝓞 K)*x : 𝓞 K) : K)) _ (h₂ φ v)
  have h₃ (x : 𝓞 K) (φ : K →+* ℂ) :
      let Z := r (InfinitePlace.mk φ)*Y
      (Z/W ≤ ‖φ (x : K)‖ ∧ ‖φ (x : K)‖ ≤ W*Z) ↔
      (r (InfinitePlace.mk φ)*(h*Y)/W ≤ ‖φ (((h : 𝓞 K)*x : 𝓞 K) : K)‖ ∧
        ‖φ (((h : 𝓞 K)*x : 𝓞 K) : K)‖ ≤ W*(r (InfinitePlace.mk φ)*(h*Y))) := by
    dsimp only
    rw [radial_shift,mul_left_comm (r _) (h:ℝ),mul_div_assoc (h:ℝ),mul_left_comm W (h:ℝ),
      mul_le_mul_iff_right₀ hh',mul_le_mul_iff_right₀ hh']
  constructor
  · intro j v φ
    have hx := (mem_shapeSet hr hW' hy.le).mp j.property φ
    simp only [map_add]
    exact (hshift j.val v φ).1 ((h₃ j.val φ).mp hx)
  intro x hx
  obtain ⟨j,v,rfl⟩ := split_cube e hh x
  refine ⟨⟨j,(mem_shapeSet hr hW' hy.le).mpr ?_⟩,v,rfl⟩
  intro φ
  have h := hx φ
  simp only [map_add] at h
  exact (h₃ j φ).mpr ((hshift j v φ).2 h)

theorem shape_grid (e : Coordinates K) {a R W : ℝ} (ha : 1 < a)
    (hR : 0 < R) (hW : 1 ≤ W) :
    ∀ᶠ Y : ℝ in atTop, ∀ {r : InfinitePlace K → ℝ}, ProfileBound r R →
      ∀ h : ℕ, 0 < h →
      (∀ j : ↥(shapeSet r R W Y), ∀ v : ↥(cube e h),
        WithinProfile r (a*W) (h*Y) ((h : 𝓞 K)*j.val + v.val)) ∧
      (∀ x, WithinProfile r (W/a) (h*Y) x → ∃ j : ↥(shapeSet r R W Y),
        ∃ v : ↥(cube e h), (h : 𝓞 K)*j.val + v.val = x) := by
  obtain ⟨B,_,hcap⟩ := cube_embedding_cap e
  filter_upwards [eventually_ge_atTop (B*(R*W)/(1-1/a)),eventually_gt_atTop (0:ℝ)] with Y hY hy
  exact shape_grid_at e ha hR hW hcap hy hY


end SarnakK.PrimeTransfer
