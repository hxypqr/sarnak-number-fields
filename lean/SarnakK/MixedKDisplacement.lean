module

public import SarnakK.MixedKNoSlope

/-!
# The actual logarithmic displacement on the rich graph

The chosen representative is the ratio in the mixed unit group before
projection. Thus the displacement used in the Fourier estimate agrees
with that in the local polynomial comparisons.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

open MarkGraph
variable {P : BallSupply K} {Z : Finset (𝓞 K)}
  {F : ↥Z → 𝓞 K → ℂ} {u H N : ℕ} {E : Arcs Z (P.T (2^u))}
  {L X B C θ : ℝ}

theorem mixed_ratio_bound {x y : 𝓞 K} {b : ℝ}
    (hL : 0 < L) (hX : 0 < X) (hx : x ≠ 0) (hy : y ∈ annulus K L X)
    (hd : ‖arch K x - arch K y‖ ≤ b) :
    ‖(embedUnit x / embedUnit y).val - 1‖ ≤ L*b/X := by
  let a := scaleUnit X * embedUnit x
  let c := scaleUnit X * embedUnit y
  have ha : a.val = X⁻¹ • arch K x := scaled_embed_val hX hx
  have hc : c.val = X⁻¹ • arch K y := scaled_embed_val hX (band_point_ne hL hX hy)
  have hc' : c.val ∈ mixedBand K L := by rw [hc,mixedBand_iff_annulus hX]; exact hy
  have hea : embedUnit x / embedUnit y = c⁻¹*a := by
    unfold a c
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left,div_eq_mul_inv,mul_comm]
  rw [hea,Units.val_mul,← show (c⁻¹).val*c.val = 1 from c.inv_val,← mul_sub]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
    (mixedBand_size (mixedBand_inv hL hc')) (norm_nonneg _)).trans ?_)
  rw [ha,hc,← smul_sub,_root_.norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hX)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity)) hL.le).trans_eq ?_
  ring

def logDisplacement {Q : Finset (𝓞 K)} (T : ℝ) (e : ((↥Z × ↥Q) × (↥Z × ↥Q))) : J → ℝ :=
  T • logCoord (embedUnit (e.2.1.val*e.1.2.val) / embedUnit (e.1.1.val*e.2.2.val))

theorem rich_log_bound (hL : 0 < L) (hX : 0 < X) (hB : 0 < B) (hH : 0 < H)
    (h : Rich Z (P.T (2^u)) E F H (2^u) N L X B C θ)
    (hroom : 16*L*B ≤ X/H)
    {x y : ↥Z} {p q : ↥(P.T (2^u))} (he : ((x,q),(y,p)) ∈ E) :
    ‖logCoord (embedUnit (y.val*q.val) / embedUnit (x.val*p.val))‖ ≤ 16*L*B/(X/H) := by
  have hq : 0 < ((2^u:ℕ):ℝ) := by positivity
  have hy := band_point_ne hL hX (h.centre y.property)
  have hq' : q.val ≠ 0 := fun hz => (P.bounds _ _ q.property).1.ne_zero (by simp [hz])
  have hhx : x.val*p.val ∈ annulus K (2*L) (X*((2^u:ℕ):ℝ)) :=
    band_dyadic_product hL (by positivity) (by rw [mul_div_cancel_right₀ _ hq.ne'])
      (h.centre x.property) p.property
  have hd := arch_upper (by positivity : 0 ≤ 2*(2*((2^u:ℕ):ℝ))*(B*H)) (h.near _ he)
  change ‖arch K (p.val*x.val) - arch K (q.val*y.val)‖ ≤ _ at hd
  rw [mul_comm p.val,mul_comm q.val,norm_sub_rev] at hd
  let z := embedUnit (y.val*q.val) / embedUnit (x.val*p.val)
  have hz : ‖z.val-1‖ ≤ 8*L*B/(X/H) := by
    apply (mixed_ratio_bound (by positivity) (by positivity) (mul_ne_zero hy hq') hhx hd).trans_eq
    field_simp
    ring
  have hz' : ‖z.val-1‖ ≤ 1/2 := hz.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hc := logCoord_diff hz' (y:=1) (by simp) j
  rw [logCoord_one,sub_zero,Units.val_one] at hc
  rw [Real.norm_eq_abs]
  refine hc.trans ((mul_le_mul_of_nonneg_left hz (by norm_num)).trans_eq ?_)
  ring

theorem rich_displaced (R : ArchPeriod K) (hL : 0 < L) (hX : 0 < X) (hB : 0 < B)
    (hH : 0 < H) (h : Rich Z (P.T (2^u)) E F H (2^u) N L X B C θ)
    (hroom : 16*L*B ≤ X/H) :
    R.Displaced E (logDisplacement (X/H)) (X/H) (16*L*B) := by
  intro x y p q he
  have hx := band_point_ne hL hX (h.centre x.property)
  have hy := band_point_ne hL hX (h.centre y.property)
  have hp : p.val ≠ 0 := fun hz => (P.bounds _ _ p.property).1.ne_zero (by simp [hz])
  have hq : q.val ≠ 0 := fun hz => (P.bounds _ _ q.property).1.ne_zero (by simp [hz])
  refine ⟨_,?_,rfl,rich_log_bound hL hX hB hH h hroom he⟩
  rw [map_div,← R.point_mul hy hq,← R.point_mul hx hp]
  rfl

theorem Displaced.bounded {R : ArchPeriod K} {Q : Finset (𝓞 K)} {G : Arcs Z Q}
    {T : ℝ} {Δ : ((↥Z × ↥Q) × (↥Z × ↥Q)) → Fin (Module.finrank ℚ K) → ℝ}
    (hd : R.Displaced G Δ T B) (hT : 0 < T) :
    ∀ e ∈ G, ‖Δ e‖ ≤ B := by
  rintro ⟨⟨x,q⟩,y,p⟩ he
  obtain ⟨z,_,hz,hz'⟩ := hd x y p q he
  rw [← hz,_root_.norm_smul,Real.norm_eq_abs,abs_of_pos hT,mul_comm]
  exact (le_div_iff₀ hT).mp hz'

end SarnakK.PrimeTransfer.ArchPeriod
