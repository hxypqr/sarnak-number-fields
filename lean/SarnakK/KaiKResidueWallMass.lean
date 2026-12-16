module

public import SarnakK.KaiKResidueRamp

/-!
# Integral mass of smooth walls relative to the integer lattice
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw Hecke MeasureTheory ColourMatrix Frequency
open scoped Classical BigOperators ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
local notation "V" => mixedEmbedding.mixedSpace K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "Λ" => mixedEmbedding.integerLattice K
local notation "T" => Fin (Module.finrank ℚ K) → ℝ

variable {F : mixedEmbedding.mixedSpace K →L[ℝ] (Fin (Module.finrank ℚ K) → ℝ)}
  {e : Coordinates K} {u : (𝓞 K)ˣ} {a : Fin (Module.finrank ℚ K) → ℝ}
  {x : mixedEmbedding.mixedSpace K} {D b h : ℝ}

theorem tile_integrable (hF : ∀ x, F (arch K (x*u.val)) = rawTime e x)
    (a : J → ℝ) (hh : 0 < h) : Integrable ((tile F a h).indicator (1 : V → ℝ)) volume := by
  refine (integrable_indicator_iff (tile_measurable _ _)).mpr (integrableOn_const ?_)
  intro ht
  have hx := tile_volume hF a hh
  rw [measureReal_def,ht,ENNReal.toReal_top] at hx
  exact (mul_pos (pow_pos hh _) (ZLattice.covolume_pos _ _)).ne hx

def walls (F : V →L[ℝ] (J → ℝ)) (a : J → ℝ) (h D b : ℝ) : Walls K :=
  ⟨D,b,h⁻¹ • F,h⁻¹ • a⟩

theorem walls_diff (i : J) :
    (walls F a h D b).B x i - (walls F a h D b).a i = (F x i - a i)/h := by
  simp only [walls,smul_apply,Pi.smul_apply,smul_eq_mul,←mul_sub,
    div_eq_inv_mul]

theorem walls_outer (hh : 0 < h) (hD : 0 < D) (hb : b ≤ 1)
    (hx : (walls F a h D b).mask x ≠ 0) :
    x ∈ tile F (fun i => a i - h / D) (h * (1+2/D)) := by
  intro i
  have hi := Walls.outer (w := walls F a h D b) hD hx i
  rw [walls_diff] at hi
  change -b/D < (F x i-a i)/h ∧ (F x i-a i)/h < 1+b/D at hi
  rw [lt_div_iff₀ hh,div_lt_iff₀ hh] at hi
  have hm := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hD.le) hh.le
  change a i - h/D ≤ F x i ∧ F x i < a i - h/D + h*(1+2/D)
  simp only [div_eq_mul_inv] at hm hi ⊢
  constructor <;> linarith only [hi.1,hi.2,hm]

theorem walls_inner (hh : 0 < h) (hD : 0 < D) (hb : 0 ≤ b)
    (hx : x ∈ tile F (fun i => a i + h / D) (h * (1-2/D))) :
    (walls F a h D b).mask x = 1 := by
  refine Walls.inner hD fun i => ?_
  rw [walls_diff]
  change (1-b)/D ≤ (F x i-a i)/h ∧ (F x i-a i)/h ≤ 1-(1-b)/D
  rw [le_div_iff₀ hh,div_le_iff₀ hh]
  have hm := mul_nonneg (div_nonneg hb hD.le) hh.le
  have hi : a i + h/D ≤ F x i ∧ F x i < a i + h/D + h * (1-2/D) := hx i
  simp only [div_eq_mul_inv] at hm hi ⊢
  constructor <;> linarith only [hi.1,hi.2,hm]

theorem walls_mass (hF : ∀ x, F (arch K (x*u.val)) = rawTime e x)
    (hh : 0 < h) (hD : 2 < D) (hb : b ∈ Set.Icc (0:ℝ) 1) (a : J → ℝ) :
    (∫ x, (walls F a h D b).mask x) / ZLattice.covolume Λ ∈
      Set.Icc ((h * (1-2/D))^dK) ((h * (1+2/D))^dK) := by
  have hD' : 0 < D := by linarith
  have hm : 0 < h * (1-2/D) :=
    mul_pos hh (sub_pos.mpr ((div_lt_one hD').mpr hD))
  have hp : 0 < h * (1+2/D) := by positivity
  let A := tile F (fun i => a i + h / D) (h * (1-2/D))
  let B := tile F (fun i => a i - h / D) (h * (1+2/D))
  let w := walls F a h D b
  have h₁ : A.indicator (1 : V → ℝ) ≤ w.mask := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx,walls_inner hh hD' hb.1 hx,Pi.one_apply]
    rw [Set.indicator_of_notMem hx]
    exact w.mask_nonneg x
  have h₂ : w.mask ≤ B.indicator (1 : V → ℝ) := by
    intro x
    by_cases hx : w.mask x = 0
    · rw [hx]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    rw [Set.indicator_of_mem (show x ∈ B from walls_outer hh hD' hb.2 hx)]
    exact w.mask_le_one x
  have hw : Integrable w.mask volume :=
    (tile_integrable hF _ hp).mono' w.smooth.continuous.aestronglyMeasurable
      (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (w.mask_nonneg x)]
                                         exact h₂ x))
  have hi := integral_mono (tile_integrable hF _ hm) hw h₁
  have hj := integral_mono hw (tile_integrable hF _ hp) h₂
  rw [integral_indicator_one (tile_measurable _ _),tile_volume hF _ hm] at hi
  rw [integral_indicator_one (tile_measurable _ _),tile_volume hF _ hp] at hj
  exact ⟨(le_div_iff₀ (ZLattice.covolume_pos _ _)).mpr hi,
    (div_le_iff₀ (ZLattice.covolume_pos _ _)).mpr hj⟩

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
