module

public import SarnakK.PhasePrincipal
public import SarnakK.PhaseDecay
public import SarnakK.PhaseFourier

/-!
# Transferring a frequency shift between the prime sum and the smoothing kernel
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


open ColourMatrix Filter

def Fast (ρ : ℝ) (χ : R.Torus →ₜ* Circle) : Prop :=
  ∃ z ∈ R.ball ρ, 3/4 < ‖(χ z:ℂ)-1‖

omit [MeasurableSpace R.Torus] [BorelSpace R.Torus] in
theorem shifted_band {ξ χ : R.Torus →ₜ* Circle} {δ ρ : ℝ}
    (hd : δ ≤ ρ) (hc : R.Calm δ χ) (hf : R.Fast ρ χ) (hx : R.Calm ρ ξ) :
    R.Quiet δ (ξ*χ) ∧ ¬R.Quiet ρ (ξ*χ) := by
  constructor
  · intro z hz
    have hz' : z ∈ R.ball ρ := by
      obtain ⟨u,hu,rfl⟩ := hz
      exact ⟨u,lt_of_lt_of_le hu hd,rfl⟩
    change ‖((ξ z * χ z:Circle):ℂ)-1‖ ≤ _
    exact (circle_mul_distance _ _).trans
      ((add_le_add (hx z hz') (hc z hz)).trans_eq (by norm_num))
  intro h
  obtain ⟨z,hz,hn⟩ := hf
  have hh := h z hz
  change ‖((ξ z * χ z:Circle):ℂ)-1‖ ≤ _ at hh
  have he : ‖(χ z:ℂ)-1‖ = ‖((ξ z * χ z : Circle):ℂ) - (ξ z:ℂ)‖ := by
    rw [← circle_distance,mul_div_cancel_left]
  rw [he] at hn
  have hu := norm_sub_le (((ξ z * χ z : Circle):ℂ)-1) ((ξ z:ℂ)-1)
  rw [sub_sub_sub_cancel_right] at hu
  linarith only [hn,hu,hh,hx z hz]

omit [BorelSpace R.Torus] [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem shift_amp (U : BallSupply K) (Q : ℕ) (v : C(R.Torus,ℂ))
    (ξ χ : R.Torus →ₜ* Circle) {σ : ↥(normOne K) →ₜ* Circle} {t : ℝ}
    (hc : (ξ*χ).comp R.project = polarChar σ t) :
    (∑ p : ↥(U.T Q), amp μ v (fun i : ↥(U.T Q) => R.point i.val)
      (fun i => (edgeAtom U Q i.val:ℂ) * (χ (R.point i.val):ℂ)) ξ p) =
      coeff μ v ξ * edgeCharacter U (1 : MulChar (labelRing K 1) ℂ) Q σ t := by
  unfold edgeCharacter
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp : p.val ≠ 0 := fun he => (U.bounds _ _ p.property).1.ne_zero (by simp [he])
  have hχ : ((ξ (R.point p.val) * χ (R.point p.val) : Circle):ℂ) = archPhase σ t p.val := by
    change ((ξ*χ).comp R.project (embedUnit p.val):ℂ) = _
    rw [hc,polarChar_eval σ t hp]
  rw [← hχ,MulChar.one_apply (one_residue_unit _),Circle.coe_mul]
  unfold amp
  ring

end SarnakK.PrimeTransfer.ArchPeriod
