module

public import SarnakK.CharBridgeDistance
public import SarnakK.CharBridgeSmear
public import SarnakK.CharBridgeDouble

/-! # Recovering additive distances from multiplicative neighborhoods -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open CompactFourier MeasureTheory

namespace ArchPeriod
variable (R : ArchPeriod K)

def point (x : 𝓞 K) : R.Torus := R.project (embedUnit x)

theorem point_mul {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) :
    R.point (x*y) = R.point x * R.point y := by
  simp only [point,embedUnit_mul hx hy,map_mul]

set_option maxHeartbeats 1200000 in
theorem close_bound {B Y r : ℝ} (hB : 0 < B) (hY : 0 < Y)
    (hR : (B*4)^2 < Real.exp R.step) (hr : r ≤ 1/2)
    {x y : 𝓞 K} (hx : x ∈ annulus K B Y) (hy : y ∈ annulus K B Y)
    {u v w z : R.Torus} (hu : u ∈ R.ball r) (hv : v ∈ R.ball r)
    (hw : w ∈ R.ball r) (hz : z ∈ R.ball r)
    (he : R.point x * (u*v) = R.point y * (w*z)) :
    ‖arch K x - arch K y‖ ≤ 6*B*Y*r := by
  obtain ⟨u,hu,rfl⟩ := hu
  obtain ⟨v,hv,rfl⟩ := hv
  obtain ⟨w,hw,rfl⟩ := hw
  obtain ⟨z,hz,rfl⟩ := hz
  change ‖u.val-1‖ < r at hu
  change ‖v.val-1‖ < r at hv
  change ‖w.val-1‖ < r at hw
  change ‖z.val-1‖ < r at hz
  obtain ⟨hb,hb'⟩ := band_product hr hu.le hv.le
  obtain ⟨hc,hc'⟩ := band_product hr hw.le hz.le
  let X := scaleUnit Y * embedUnit x
  let W := scaleUnit Y * embedUnit y
  have hX : X.val = Y⁻¹ • arch K x := scaled_embed_val hY (band_point_ne hB hY hx)
  have hW : W.val = Y⁻¹ • arch K y := scaled_embed_val hY (band_point_ne hB hY hy)
  have ha : X.val ∈ mixedBand K B := by rw [hX,mixedBand_iff_annulus hY]; exact hx
  have hd : W.val ∈ mixedBand K B := by rw [hW,mixedBand_iff_annulus hY]; exact hy
  have hm : X*(u*v) = W*(w*z) := by
    refine R.project_injective (by positivity) hR
      (mixedBand_mul hB (by norm_num) ha hb) (mixedBand_mul hB (by norm_num) hd hc) ?_
    unfold X W
    unfold point at he
    simp only [map_mul,mul_assoc]
    rw [he]
  have ht : X.val * (u.val*v.val) = W.val * (w.val*z.val) := congrArg Units.val hm
  have hd₁ := band_displacement hB ha hb'
  have hd₂ := band_displacement hB hd hc'
  rw [← ht,norm_sub_rev] at hd₂
  have ht' : ‖X.val-W.val‖ ≤ 6*B*r := by
    rw [show X.val - W.val = (X.val-X.val*(u.val*v.val)) +
      (X.val*(u.val*v.val)-W.val) by ring]
    exact (norm_add_le _ _).trans ((add_le_add hd₁ hd₂).trans_eq (by ring))
  rw [hX,hW,← smul_sub,_root_.norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hY),← div_eq_inv_mul,div_le_iff₀ hY] at ht'
  exact ht'.trans_eq (by ring)

end ArchPeriod
end SarnakK.PrimeTransfer
