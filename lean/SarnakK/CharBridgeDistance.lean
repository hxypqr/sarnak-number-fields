module

public import SarnakK.CharBridgePolar
public import SarnakK.CharBridgeVolume
public import SarnakK.RaisingBridgeProfiles

/-! # Separation and multiplication on bounded Archimedean regions -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem lattice_gap {x y : 𝓞 K} (h : ‖arch K x - arch K y‖ < 1) : x = y := by
  rw [← map_sub] at h
  by_contra hn
  have hp : 0 < Ideal.absNorm (Ideal.span {x-y}) := Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp (sub_ne_zero.mpr hn)))
  have hh : 1 ≤ mixedEmbedding.norm (arch K (x-y)) := by rw [norm_arch]; exact_mod_cast hp
  let z := arch K (x-y)
  have hz : mixedEmbedding.norm z ≤ ‖z‖ ^ dK := by
    rw [mixedEmbedding.norm_apply,← InfinitePlace.sum_mult_eq (K:=K),
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (normAtPlace_nonneg v z) _)
      fun v hv => pow_le_pow_left₀ (normAtPlace_nonneg _ _) ?_ _
    rw [norm_eq_sup'_normAtPlace]
    exact Finset.le_sup' (fun v => normAtPlace v z) hv
  exact not_lt_of_ge (hh.trans hz) (pow_lt_one₀ (norm_nonneg _) h Module.finrank_pos.ne')

theorem band_near_one {x : V} (hx : ‖x-1‖ ≤ 1/2) : x ∈ mixedBand K 2 := by
  intro v
  have h := place_norm_shift v x 1
  have h' := place_norm_shift v 1 x
  rw [map_one,dist_eq_norm] at h
  rw [map_one,dist_comm,dist_eq_norm] at h'
  rw [mem_Icc]
  constructor <;> linarith

theorem band_point_ne {L Y : ℝ} (hL : 0 < L) (hY : 0 < Y)
    {x : 𝓞 K} (hx : x ∈ annulus K L Y) : x ≠ 0 := by
  let φ : K →+* ℂ := (IsAlgClosed.lift (R:=ℚ)).toRingHom
  have h := (div_pos hY hL).trans_le (mem_annulus.mp hx φ).1
  intro he
  simp [he] at h

theorem band_product {x y : V} {r : ℝ} (hr : r ≤ 1/2)
    (hx : ‖x-1‖ ≤ r) (hy : ‖y-1‖ ≤ r) :
    x*y ∈ mixedBand K 4 ∧ ‖x*y-1‖ ≤ 3*r := by
  have hb := band_near_one (hx.trans hr)
  have hc := band_near_one (hy.trans hr)
  refine ⟨by rw [show (4:ℝ) = 2*2 by norm_num]; exact mixedBand_mul (by norm_num) (by norm_num) hb hc,?_⟩
  rw [show x*y-1=(x-1)*y+(y-1) by ring]
  refine (norm_add_le _ _).trans ?_
  have hh := (norm_mul_le (x-1) y).trans (mul_le_mul hx (mixedBand_size hc)
    (norm_nonneg _) ((norm_nonneg _).trans hx))
  linarith

theorem band_displacement {r B : ℝ} (hB : 0 < B) {x w : V}
    (hx : x ∈ mixedBand K B) (hw : ‖w-1‖ ≤ r) :
    ‖x - x*w‖ ≤ B*r := by
  rw [norm_sub_rev,show x*w-x=x*(w-1) by ring]
  exact (norm_mul_le _ _).trans (mul_le_mul (mixedBand_size hx) hw (norm_nonneg _) hB.le)

def scaleUnit (Y : ℝ) : Vˣ := positiveRay K (-Real.log Y)

theorem scaled_embed_val {Y : ℝ} (hY : 0 < Y) {x : 𝓞 K} (hx : x ≠ 0) :
    (scaleUnit Y * embedUnit x).val = Y⁻¹ • arch K x := by
  rw [Units.val_mul,embedUnit_val hx]
  change (Real.exp (-Real.log Y) • (1:V)) * arch K x = _
  rw [Real.exp_neg,Real.exp_log hY,smul_mul_assoc,one_mul]

end SarnakK.PrimeTransfer
