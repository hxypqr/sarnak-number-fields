module

public import SarnakK.PrimeSupport
public import SarnakK.CubeCount
public import SarnakK.TimeMultiplication
public import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Volumes of coordinate tiles after multiplication by any unit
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

open scoped Pointwise
local notation "J" => Fin (Module.finrank ℚ K)
local notation "Λ" => mixedEmbedding.integerLattice K

variable {F : mixedEmbedding.mixedSpace K →L[ℝ] (Fin (Module.finrank ℚ K) → ℝ)}
  {e : Coordinates K} {u : (𝓞 K)ˣ}

def tile (F : V →L[ℝ] (J → ℝ)) (a : J → ℝ) (l : ℝ) : Set V :=
  {x | ∀ i, F x i ∈ Set.Ico (a i) (a i+l)}

theorem tile_measurable (a : J → ℝ) (l : ℝ) : MeasurableSet (tile F a l) := by
  simp only [tile,Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i => ((continuous_apply i).comp F.continuous).measurable
    measurableSet_Ico)

theorem tile_fundamental (hF : ∀ x, F (arch K (x*u.val)) = rawTime e x) (a : J → ℝ) :
    IsAddFundamentalDomain (↥Λ) (tile F a 1) volume := by
  refine IsAddFundamentalDomain.mk' (tile_measurable _ _).nullMeasurableSet ?_
  intro x
  let z := e.symm (fun i => -⌊F x i - a i⌋)
  have he (b : R) : arch K (b*u.val) + x ∈ tile F a 1 ↔ b = z := by
    simp only [tile,Set.mem_ofPred_eq,map_add,hF,Pi.add_apply,rawTime,Set.mem_Ico]
    change (∀ i, a i ≤ (e b i:ℝ) + F x i ∧ (e b i:ℝ) + F x i < a i + 1) ↔ _
    rw [← e.injective.eq_iff]
    unfold z
    rw [e.apply_symm_apply]
    constructor
    · intro hb
      funext i
      rw [eq_neg_iff_add_eq_zero,add_comm,←eq_neg_iff_add_eq_zero,Int.floor_eq_iff,Int.cast_neg]
      exact ⟨by linarith [(hb i).1],by linarith [(hb i).2]⟩
    intro hb i
    rw [hb,Int.cast_neg]
    constructor
    · linarith [Int.floor_le (F x i - a i)]
    · linarith [Int.lt_floor_add_one (F x i - a i)]
  refine ⟨⟨arch K (z*u.val),⟨z*u.val,rfl⟩⟩,(he z).mpr rfl,?_⟩
  rintro ⟨y,w,hw⟩ hy
  change arch K w = y at hw
  subst y
  change arch K w + x ∈ tile F a 1 at hy
  have hw : w * ↑u⁻¹ * u.val = w := by rw [mul_assoc,Units.inv_mul,mul_one]
  have hb := (he (w*↑u⁻¹)).mp (by rwa [hw])
  exact Subtype.ext (show arch K w = arch K (z*u.val) by rw [←hb,hw])

theorem tile_scale (a : J → ℝ) {l : ℝ} (hl : 0 < l) :
    tile F a l = l • tile F (l⁻¹ • a) 1 := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hl.ne']
  simp only [tile,Set.mem_ofPred_eq,map_smul,Pi.smul_apply,smul_eq_mul,Set.mem_Ico]
  apply forall_congr'
  intro i
  rw [← mul_le_mul_iff_right₀ hl,← mul_lt_mul_iff_of_pos_left hl]
  field_simp

theorem tile_volume (hF : ∀ x, F (arch K (x*u.val)) = rawTime e x) (a : J → ℝ)
    {l : ℝ} (hl : 0 < l) :
    volume.real (tile F a l) = l^dK * ZLattice.covolume Λ := by
  rw [tile_scale a hl,measureReal_def,Measure.addHaar_smul_of_nonneg _ hl.le,
    mixedEmbedding.finrank,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ZLattice.covolume_eq_measure_fundamentalDomain _ _ (tile_fundamental hF (l⁻¹ • a))]
  rfl

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
