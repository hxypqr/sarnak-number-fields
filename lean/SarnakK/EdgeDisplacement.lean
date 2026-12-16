module

public import SarnakK.SignBridgeGraphRich
public import SarnakK.EdgeSmears
public import SarnakK.RowBridgeInverse
public import SarnakK.CharBridgeProducts

/-!
# From Galois coordinates to multiplicative displacement on the period quotient
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K

variable (R : ArchPeriod K) [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

open MarkGraph

omit [MeasurableSpace R.Torus] [BorelSpace R.Torus] in
theorem ratio_close {L X h δ : ℝ} (hL : 0 < L) (hX : 0 < X) {x y : 𝓞 K}
    (hx : x ≠ 0) (hy : y ∈ annulus K L X)
    (hd : ‖arch K x - arch K y‖ ≤ h) (hl : L*h < δ*X) :
    (R.point y)⁻¹ * R.point x ∈ R.ball δ := by
  let a := scaleUnit X * embedUnit x
  let b := scaleUnit X * embedUnit y
  have ha : a.val = X⁻¹ • arch K x := scaled_embed_val hX hx
  have hb : b.val = X⁻¹ • arch K y := scaled_embed_val hX (band_point_ne hL hX hy)
  have hb' : b.val ∈ mixedBand K L := by rw [hb,mixedBand_iff_annulus hX]; exact hy
  refine ⟨b⁻¹*a,?_,?_⟩
  · change ‖(b⁻¹).val*a.val-1‖ < δ
    rw [← show (b⁻¹).val*b.val = 1 from b.inv_val,← mul_sub]
    refine (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right
      (mixedBand_size (mixedBand_inv hL hb')) (norm_nonneg _)).trans_lt ?_)
    rw [ha,hb,← smul_sub,_root_.norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hX)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity)) hL.le).trans_lt ?_
    rw [mul_comm (X⁻¹),← mul_assoc,← div_eq_mul_inv]
    exact (div_lt_iff₀ hX).mpr hl
  · unfold b a point
    simp only [map_mul,map_inv,mul_inv_rev, mul_assoc,inv_mul_cancel_left]

theorem arch_difference (x y : 𝓞 K) (φ : K →+* ℂ) :
    ‖φ (x:K) - φ (y:K)‖ ≤ ‖arch K x - arch K y‖ := by
  have hv := Finset.le_sup' (fun v => normAtPlace v (arch K (x-y)))
    (Finset.mem_univ (InfinitePlace.mk φ))
  have he : normAtPlace (InfinitePlace.mk φ) (arch K (x-y)) = ‖φ (↑(x-y : 𝓞 K))‖ :=
    normAtPlace_apply _ _
  rw [RingOfIntegers.coe_eq_algebraMap,map_sub (algebraMap (𝓞 K) K),map_sub φ] at he
  rw [← map_sub (arch K),norm_eq_sup'_normAtPlace]
  exact he.symm.trans_le hv

theorem arch_upper {x y : 𝓞 K} {T : ℝ} (ht : 0 ≤ T)
    (h : ∀ φ : K →+* ℂ, ‖φ (x:K)-φ (y:K)‖ ≤ T) :
    ‖arch K x - arch K y‖ ≤ T := by
  rw [← map_sub]
  apply OrdinaryLaw.arch_norm_le ht
  intro v
  change normAtPlace v (mixedEmbedding K ((x-y : 𝓞 K) : K)) ≤ _
  rw [normAtPlace_apply,← InfinitePlace.norm_embedding_eq,
    RingOfIntegers.coe_eq_algebraMap,map_sub,map_sub]
  exact h _

end SarnakK.PrimeTransfer.ArchPeriod
