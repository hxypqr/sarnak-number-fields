module

public import SarnakK.CharBridgeBroad

/-! # Bounding the archimedean parameters by testing the exponential map -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open NormedSpace

/-- The scalar frequency in every tangent direction of norm at most one is at most M.
This includes the Mellin parameters at the real and complex places and the angular
frequencies on the complex factors. -/
def ArchHeight (φ : V → ℂ) (M : ℝ) : Prop :=
  ∀ z : V, ‖z‖ ≤ 1 → ∃ t : ℝ, |t| ≤ M ∧
    ∀ r : ℝ, φ (exp (r • z)) = (Circle.exp (r*t) : ℂ)

theorem Angular.exponential {φ : V → ℂ} (ha : Angular φ) (z : V) :
    ∃ t : ℝ, ∀ r : ℝ, φ (exp (r • z)) = (Circle.exp (r*t) : ℂ) := by
  have hu (x : V) : mixedEmbedding.norm (exp x) ≠ 0 :=
    ((isUnit_exp x).map mixedEmbedding.norm).ne_zero
  have hc : Continuous (fun r : ℝ => φ (exp (r • z))) := by
    rw [continuous_iff_continuousAt]
    have hf : Continuous (fun r : ℝ => exp (r • z)) :=
      exp_continuous.comp (continuous_id.smul (continuous_const (y := z)))
    exact fun r => ContinuousAt.comp (f := fun a : ℝ => exp (a • z))
      (ha.cont _ (hu (r • z))) hf.continuousAt
  have hm (r : ℝ) : φ (exp (r • z)) ∈ Submonoid.unitSphere ℂ := by
    change φ (exp (r • z)) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,ha.unit _ (hu _)]
  let f : C(ℝ,Circle) := ⟨(fun r => ⟨φ (exp (r • z)),hm r⟩),hc.subtype_mk hm⟩
  have h₀ : f 0 = 1 := by
    apply Circle.ext
    change φ (exp ((0:ℝ) • z)) = 1
    rw [zero_smul,exp_zero,ha.one]
  have h₁ (r s : ℝ) : f (r+s) = f r * f s := by
    apply Circle.ext
    rw [Circle.coe_mul]
    change φ (exp ((r+s) • z)) = φ (exp (r • z)) * φ (exp (s • z))
    rw [add_smul,exp_add,ha.mul _ _ (hu _) (hu _)]
  obtain ⟨t,ht⟩ := real_wave f h₀ h₁
  exact ⟨t,fun r => congrArg (fun u : Circle => (u:ℂ)) (ht r)⟩

variable (K) in
theorem exponential_ball :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z : V, ‖z‖ < δ → ‖exp z-1‖ ≤ 2*‖z‖ := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp
    ((hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := V)).isLittleO.bound (by norm_num : (0:ℝ) < 1))
  refine ⟨min r 1,lt_min hr zero_lt_one,min_le_right _ _,?_⟩
  intro z hz
  have h := he (show dist z 0 < r by rw [dist_zero_right]; exact hz.trans_le (min_le_left _ _))
  change ‖exp z - exp (0:V) - (z - 0)‖ ≤ 1 * ‖z-0‖ at h
  rw [exp_zero,sub_zero,one_mul] at h
  exact (norm_le_norm_sub_add (exp z-1) z).trans (by linarith)

end SarnakK.Hecke