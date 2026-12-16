module

public import SarnakK.CharBridgeSmear
public import SarnakK.CharBridgeNear

/-! # A translated low spectrum of uniformly bounded cardinality -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open CompactFourier MeasureTheory

theorem circle_distance (u v : Circle) :
    ‖((u/v : Circle):ℂ)-1‖ = ‖(u:ℂ) - (v:ℂ)‖ := by
  rw [Circle.coe_div,div_sub_one (Circle.coe_ne_zero _),norm_div,Circle.norm_coe,div_one]

theorem circle_distance_bound (u v : Circle) :
    ‖((u/v : Circle):ℂ)-1‖ ≤ ‖(u:ℂ)-1‖ + ‖(v:ℂ)-1‖ := by
  rw [circle_distance]
  rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,dist_comm (v:ℂ) 1]
  exact dist_triangle _ _ _

namespace ArchPeriod
variable (R : ArchPeriod K)

def shift (α : Vˣ →ₜ* Circle) (χ : R.Torus →ₜ* Circle) : Vˣ →ₜ* Circle :=
  α / (χ.comp R.project)

theorem near_shift {α : Vˣ →ₜ* Circle} {χ : R.Torus →ₜ* Circle} {δ : ℝ}
    (h : NearChar α δ (1/2)) (hχ : R.Quiet δ χ) : NearChar (R.shift α χ) δ 1 := by
  intro x hx
  refine (circle_distance_bound (α x) (χ (R.project x))).trans ?_
  exact (add_le_add (h x hx) (hχ _ ⟨x,hx,rfl⟩)).trans_eq (by norm_num)

theorem quiet_quotient {α : Vˣ →ₜ* Circle} {χ ψ : R.Torus →ₜ* Circle} {δ : ℝ}
    (hχ : NearChar (R.shift α χ) δ (1/4)) (hψ : NearChar (R.shift α ψ) δ (1/4)) :
    R.Quiet δ (χ/ψ) := by
  rintro _ ⟨x,hx,rfl⟩
  have he : (χ/ψ) (R.project x) = (R.shift α ψ x)/(R.shift α χ x) := by
    change χ (R.project x) / ψ (R.project x) = α x / ψ (R.project x) / (α x / χ (R.project x))
    rw [div_div_div_cancel_left]
  rw [he]
  exact (circle_distance_bound _ _).trans
    ((add_le_add (hψ x hx) (hχ x hx)).trans_eq (by norm_num))

variable [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

include μ in
theorem shifted_count :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ α : Vˣ →ₜ* Circle, ∃ U : Finset (R.Torus →ₜ* Circle),
        (U.card:ℝ) ≤ C*(r⁻¹)^dK ∧
        ∀ χ, χ ∈ U ↔ NearChar (R.shift α χ) r (1/4) := by
  obtain ⟨c,hc,hv⟩ := R.ball_volume μ
  refine ⟨4/c,by positivity,fun r hr hr' α => ?_⟩
  by_cases he : ∃ ψ, NearChar (R.shift α ψ) r (1/4)
  · obtain ⟨ψ,hψ⟩ := he
    have hpos := (by positivity : 0 < c*r^dK).trans_le (hv r hr hr')
    obtain ⟨hf,hn⟩ := near_one_count μ (R.ball_open r).measurableSet hpos
      {χ : R.Torus →ₜ* Circle | R.Quiet r χ} (fun χ hχ => by exact hχ)
    let F := hf.toFinset.image (fun χ => χ*ψ)
    refine ⟨F.filter (fun χ => NearChar (R.shift α χ) r (1/4)),?_,fun χ => ?_⟩
    · rw [Set.ncard_eq_toFinset_card _ hf] at hn
      refine (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
        ((Nat.cast_le.mpr Finset.card_image_le).trans (hn.trans ?_))
      rw [inv_pow,← div_eq_mul_inv,div_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (hv r hr hr')
    · rw [Finset.mem_filter]
      refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
      exact Finset.mem_image.mpr ⟨χ/ψ,hf.mem_toFinset.mpr (R.quiet_quotient h hψ),
        div_mul_cancel _ _⟩
  · push Not at he
    exact ⟨∅,by simp; positivity,fun χ => by simp only [Finset.notMem_empty,false_iff]; exact he χ⟩

end ArchPeriod
end SarnakK.PrimeTransfer
