module

public import SarnakK.NormOne
public import SarnakK.ArchExtension

/-!
# Normalization in the mixed archimedean algebra

The positive radial factor is the absolute norm to the power 1/[K:ℚ].
Its removal gives a multiplicative projection from the invertible
locus to the norm-one group. The value off this locus plays no role.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField SarnakK.Frequency Topology Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

def radius (x : V) : ℝ := mixedEmbedding.norm x ^ (Module.finrank ℚ K : ℝ)⁻¹

theorem radius_pos {x : V} (hx : mixedEmbedding.norm x ≠ 0) : 0 < radius x :=
  Real.rpow_pos_of_pos ((mixedEmbedding.norm_nonneg x).lt_of_ne hx.symm) _

theorem radius_pow (x : V) : radius x ^ Module.finrank ℚ K = mixedEmbedding.norm x :=
  Real.rpow_inv_natCast_pow (mixedEmbedding.norm_nonneg x) Module.finrank_pos.ne'

theorem radius_mul (x y : V) : radius (x * y) = radius x * radius y := by
  unfold radius
  rw [map_mul,Real.mul_rpow (mixedEmbedding.norm_nonneg x) (mixedEmbedding.norm_nonneg y)]

theorem radius_smul {t : ℝ} (ht : 0 < t) (x : V) : radius (t • x) = t * radius x := by
  unfold radius
  rw [mixedEmbedding.norm_smul,abs_of_pos ht,
    Real.mul_rpow (pow_nonneg ht.le _) (mixedEmbedding.norm_nonneg x),
    Real.pow_rpow_inv_natCast ht.le Module.finrank_pos.ne']

theorem direction_normalized {x : V} (hx : mixedEmbedding.norm x ≠ 0) :
    mixedEmbedding.norm ((radius x)⁻¹ • x) = 1 := by
  rw [mixedEmbedding.norm_smul,abs_of_pos (inv_pos.mpr (radius_pos hx)),inv_pow,
    radius_pow,inv_mul_cancel₀ hx]

def direction (x : V) : ↥(normOne K) :=
  if hx : mixedEmbedding.norm x ≠ 0 then
    ⟨mixedUnit ((radius x)⁻¹ • x) (ne_of_eq_of_ne (direction_normalized hx) one_ne_zero), direction_normalized hx⟩
  else 1

theorem direction_val {x : V} (hx : mixedEmbedding.norm x ≠ 0) :
    (direction x).val.val = (radius x)⁻¹ • x := by
  rw [direction, dite_eq_left hx]
  rfl

theorem direction_normOne (u : ↥(normOne K)) : direction u.val.val = u := by
  have hu : mixedEmbedding.norm u.val.val = 1 := u.property
  apply Subtype.ext
  apply Units.ext
  rw [direction_val (ne_of_eq_of_ne hu one_ne_zero),radius,hu,Real.one_rpow,inv_one,one_smul]

theorem direction_mul {x y : V} (hx : mixedEmbedding.norm x ≠ 0)
    (hy : mixedEmbedding.norm y ≠ 0) : direction (x * y) = direction x * direction y := by
  have hm : mixedEmbedding.norm (x*y) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hx hy
  apply Subtype.ext
  apply Units.ext
  change (direction (x*y)).val.val = (direction x).val.val * (direction y).val.val
  rw [direction_val hm,direction_val hx,direction_val hy,radius_mul,
    smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_rev,mul_comm (radius y)⁻¹]

theorem direction_smul {t : ℝ} (ht : 0 < t) (x : V) : direction (t • x) = direction x := by
  by_cases hx : mixedEmbedding.norm x = 0
  · simp [direction,mixedEmbedding.norm_smul,hx]
  have hm : mixedEmbedding.norm (t • x) ≠ 0 := by
    rw [mixedEmbedding.norm_smul,abs_of_pos ht]
    exact mul_ne_zero (pow_ne_zero _ ht.ne') hx
  apply Subtype.ext
  apply Units.ext
  rw [direction_val hm,direction_val hx,radius_smul ht,mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]

theorem direction_continuousAt {x : V} (hx : mixedEmbedding.norm x ≠ 0) :
    ContinuousAt direction x := by
  have hi : IsEmbedding (fun u : ↥(normOne K) => u.val.val) :=
    (normOne_closedEmbedding K).isEmbedding
  apply hi.isInducing.continuousAt_iff.mpr
  have hn : ContinuousAt (mixedEmbedding.norm : V → ℝ) x :=
    (mixedEmbedding.continuous_norm K).continuousAt
  have hr : ContinuousAt (radius : V → ℝ) x :=
    hn.rpow_const (Or.inl hx)
  apply ((hr.inv₀ (radius_pos hx).ne').smul continuousAt_id).congr_of_eventuallyEq
  filter_upwards [hn.eventually_ne hx] with y hy
  exact direction_val hy

def angularLift (χ : ↥(normOne K) →ₜ* Circle) (x : V) : ℂ := χ (direction x)

theorem angularLift_angular (χ : ↥(normOne K) →ₜ* Circle) : Angular (angularLift χ) where
  one := by
    have h : direction (1 : V) = 1 := direction_normOne (1 : ↥(normOne K))
    rw [angularLift,h,map_one,Circle.coe_one]
  mul := by
    intro x y hx hy
    simp only [angularLift,direction_mul hx hy,map_mul,Circle.coe_mul]
  unit := fun _ _ => Circle.norm_coe _
  cont := fun _ hx => (continuous_subtype_val.comp χ.continuous).continuousAt.comp (direction_continuousAt hx)

theorem angularLift_unit (χ : ↥(normOne K) →ₜ* Circle) (e : (𝓞 K)ˣ) :
    angularLift χ (arch K e.val) = (χ (normUnits K e) : ℂ) := by
  rw [angularLift,← normUnits_val K e,direction_normOne]

end SarnakK.Hecke
