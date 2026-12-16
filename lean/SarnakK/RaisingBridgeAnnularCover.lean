module

public import SarnakK.HeckeBridgeAnnulus

/-!
# Coverage when moving to the next annulus

An aligned block has all sites in the fourfold annulus once the
radius in units of its side is large. Multiplication by an element
of the prime annulus then lands in the next grid, with the same
radius-to-side ratio.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem grid_sites_inside (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∀ᶠ Y : ℝ in atTop, ∀ h : ℕ, 0 < h → ∀ y : GridSet K L Y, ∀ v : ↥(cube e h),
    (h : 𝓞 K) * y.val + v.val ∈ annulus K (4*L) (h*Y) := by
  obtain ⟨B,hB,hcap⟩ := cube_embedding_cap e
  have hl := zero_lt_one.trans hL
  filter_upwards [eventually_ge_atTop (B * (4*L)),eventually_gt_atTop (0 : ℝ)] with Y hY hy
  intro h hh y v
  refine mem_annulus.mpr fun φ => ?_
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hu : ‖φ (v.val : K)‖ ≤ Y/(4*L) * h :=
    (hcap h _ v.property φ).trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity : 0 < 4*L)).mpr hY) hh'.le)
  have hsmall : Y/(4*L) ≤ 2*L*Y :=
    (div_le_self hy.le (by linarith : 1 ≤ 4*L)).trans
      (le_mul_of_one_le_left hy.le (by linarith))
  let u := φ (((h : 𝓞 K)*y.val : 𝓞 K) : K)
  let w := φ (v.val : K)
  have hx : (h : ℝ) * (Y/(2*L)) ≤ ‖u‖ ∧ ‖u‖ ≤ h * (2*L*Y) := by
    unfold u
    rw [radial_shift]
    exact ⟨mul_le_mul_of_nonneg_left (mem_annulus.mp y.property φ).1 hh'.le,
      mul_le_mul_of_nonneg_left (mem_annulus.mp y.property φ).2 hh'.le⟩
  simp only [map_add]
  change (h:ℝ)*Y/(4*L) ≤ ‖u+w‖ ∧ ‖u+w‖ ≤ 4*L*(h*Y)
  change ‖w‖ ≤ _ at hu
  constructor
  · have hsub := norm_sub_le (u+w) w
    rw [add_sub_cancel_right] at hsub
    linarith only [hx.1,hsub,hu,show (h:ℝ)*Y/(4*L)=Y/(4*L)*h by ring,
      show (h:ℝ)*(Y/(2*L))=2*(Y/(4*L)*h) by ring]
  · exact (norm_add_le _ _).trans ((add_le_add hx.2
      (hu.trans (mul_le_mul_of_nonneg_right hsmall hh'.le))).trans (le_of_eq (by ring)))

theorem annulus_product {x y : 𝓞 K} {L M X Y : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hX : 0 ≤ X)
    (hx : x ∈ annulus K L X) (hy : y ∈ annulus K M Y) :
    x*y ∈ annulus K (L*M) (X*Y) := by
  refine mem_annulus.mpr fun φ => ?_
  have h := mem_annulus.mp hx φ
  have h' := mem_annulus.mp hy φ
  simp only [map_mul,norm_mul]
  constructor
  · rw [mul_div_mul_comm]
    exact mul_le_mul h.1 h'.1 (div_nonneg (by
      have ht := (norm_nonneg _).trans h'.2
      exact nonneg_of_mul_nonneg_right ht hM) hM.le) (norm_nonneg _)
  rw [mul_mul_mul_comm L M X Y]
  exact mul_le_mul h.2 h'.2 (norm_nonneg _) (mul_nonneg hL.le hX)

theorem grid_push_covered (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∀ᶠ Y : ℝ in atTop, ∀ {h n : ℕ} {C C' δ δ' : ℝ},
      (G : AnnulusGrid e L Y h C δ) → (G' : AnnulusGrid e (8*L) Y (n*h) C' δ') →
      ∀ p ∈ annulus K 2 n, ∀ j v, ∃ x u, G'.toGrid.site x u = p * G.toGrid.site j v := by
  have hl := zero_lt_one.trans hL
  filter_upwards [grid_sites_inside e hL] with Y hY
  intro h n C C' δ δ' G G' p hp j v
  refine G'.cover _ ?_
  have ha := annulus_product (by norm_num) (by positivity) (by positivity)
    hp (hY h G.side j v)
  rw [Nat.cast_mul,mul_assoc]
  rw [← mul_assoc (2:ℝ) 4 L,show (2:ℝ)*4 = 8 by norm_num] at ha
  exact ha

end SarnakK.PrimeTransfer
