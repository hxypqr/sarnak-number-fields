module

public import SarnakK.KaiKResidueGeoBalance

/-! # Width of a rectangular smooth window and stability of compact bands -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw Hecke MeasureTheory ColourMatrix Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
local notation "V" => mixedEmbedding.mixedSpace K
local notation "J" => Fin (Module.finrank ℚ K)

variable {L h D b : ℝ} {x c : mixedEmbedding.mixedSpace K}
    {F : mixedEmbedding.mixedSpace K →L[ℝ] (Fin (Module.finrank ℚ K) → ℝ)}

theorem walls_close (hh : 0 < h) (hd : 1 ≤ D) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hx : (walls F (F c) h D b).weight x ≠ 0) : ‖F (x-c)‖ ≤ 2*h := by
  have hd' := zero_lt_one.trans_le hd
  have hle : b / D ≤ 1 := (div_le_one hd').mpr (hb.2.trans hd)
  rw [map_sub,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  have hi := Walls.outer (w := walls F (F c) h D b) hd'
    ((Walls.weight_ne _ _).mp hx) i
  rw [walls_diff] at hi
  change -b/D < (F x i-F c i)/h ∧ (F x i-F c i)/h < 1+b/D at hi
  rw [neg_div] at hi
  have hh₁ := (le_div_iff₀ hh).mp (show (-2:ℝ) ≤ (F x i-F c i)/h by
    linarith only [hi.1,hle])
  have hh₂ := (div_le_iff₀ hh).mp (show (F x i-F c i)/h ≤ (2:ℝ) by
    linarith only [hi.2,hle])
  exact ⟨by linarith only [hh₁],hh₂⟩

theorem band_close (hL : 1 ≤ L) (hc : c ∈ mixedBand K L)
    (hx : ‖x-c‖ ≤ (2*L)⁻¹) : x ∈ mixedBand K (2*L) := by
  have hp := zero_lt_one.trans_le hL
  have h₀ : L⁻¹ = (2*L)⁻¹ + (2*L)⁻¹ := by field_simp; ring
  have h₁ : (2*L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  intro v
  have h := place_norm_shift v c x
  have h' := place_norm_shift v x c
  rw [dist_comm,dist_eq_norm] at h
  rw [dist_eq_norm] at h'
  rw [Set.mem_Icc]
  constructor
  · linarith only [h₀,h,hx,(hc v).1]
  · linarith only [h₁,hL,h',hx,(hc v).2]

theorem walls_control {a : J → ℝ} {B : ℝ} (hh : 0 < h)
    (hd : 1 ≤ D) (hb : b ∈ Set.Icc (0:ℝ) 1) (hB : D ≤ B)
    (hF : ‖F‖ ≤ B*h) (ha : ‖a‖ ≤ B*h) : (walls F a h D b).Bounded B := by
  refine ⟨?_,?_,?_,?_⟩
  · change ‖D‖ ≤ B
    rwa [Real.norm_of_nonneg (zero_le_one.trans hd)]
  · change ‖b‖ ≤ B
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2.trans (hd.trans hB)
  · change ‖h⁻¹ • F‖ ≤ B
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hh,mul_comm h]
    exact hF
  · change ‖h⁻¹ • a‖ ≤ B
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hh,mul_comm h]
    exact ha

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
