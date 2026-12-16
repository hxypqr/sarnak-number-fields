module

public import SarnakK.PlaneKHeight
public import SarnakK.EdgeDisplacement

/-!
# The mixed logarithmic chart on every point of a short window
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

variable {L X H β c : ℝ} {e : Coordinates K} {k : ℕ}

/-- The translated unit for a lattice point relative to its window centre. -/
def atCentre (z n : 𝓞 K) : Vˣ := (embedUnit z)⁻¹ * embedUnit n

theorem centre_diff (hL : 0 < L) (hX : 0 < X) {z x y : 𝓞 K}
    (hz : z ∈ annulus K L X) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖(atCentre z x).val - (atCentre z y).val‖ ≤ L / X * ‖arch K x - arch K y‖ := by
  let b := scaleUnit X * embedUnit z
  have hb : b.val ∈ mixedBand K L := by
    unfold b
    rwa [scaled_embed_val hX (band_point_ne hL hX hz),mixedBand_iff_annulus hX]
  have he (n : 𝓞 K) (hn : n ≠ 0) :
      (atCentre z n).val = (b⁻¹).val * (X⁻¹ • arch K n) := by
    rw [← scaled_embed_val hX hn,← Units.val_mul]
    unfold atCentre b
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  rw [he x hx,he y hy,← mul_sub,← smul_sub]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
    (mixedBand_size (mixedBand_inv hL hb)) (norm_nonneg _)).trans_eq ?_)
  rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hX),← mul_assoc,div_eq_mul_inv]

theorem centre_ball (e : Coordinates K) (hL : 1 < L) (hβ : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {X H : ℝ}, 0 < X → 0 < H → H ≤ δ*X →
      ∀ z ∈ annulus K L X, ∀ n, n-z ∈ centredBox e (β*H) →
        n ≠ 0 ∧ ‖(atCentre z n).val-1‖ ≤ 1/2 := by
  have hl := zero_lt_one.trans hL
  obtain ⟨M,hM,hm⟩ := centred_embedding_cap e
  obtain ⟨δ,hδ,hi⟩ := centred_inside e hL hβ
  refine ⟨min 1 (min δ (2*L*M*β)⁻¹),by positivity,min_le_left _ _,?_⟩
  intro X H hX hH hle z hz n hn
  have h₁ := hle.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) hX.le)
  have h₂ := hle.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _)) hX.le)
  have hn' := band_point_ne (by positivity : 0 < 2*L) hX (hi X H hX hH h₁ z hz n hn)
  have hd := centre_diff hl hX hz hn' (band_point_ne hl hX hz)
  rw [show atCentre z z = 1 from inv_mul_cancel _,Units.val_one] at hd
  have h₃ : ‖arch K n - arch K z‖ ≤ M*(β*H) := by
    apply arch_upper (by positivity)
    intro φ
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,← map_sub,← map_sub]
    exact hm _ (by positivity) _ hn φ
  refine ⟨hn',hd.trans ((mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_)⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₂ hβ.le) hM.le) (by positivity)).trans_eq ?_
  field_simp

end SarnakK.PrimeTransfer.ArchPeriod
