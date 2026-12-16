module

public import SarnakK.RowBridgeMass

/-!
# Retained size of the nominal entropy window

A unit-balanced nominal multiplier gives comparable preimages in
every direction. The iterative shrinkages retain at least half
of the initial time and site radii.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter NumberField MeasureTheory Metric
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)

structure PrefixWindow (e : Coordinates K) (A : EntropyWindow e R U) (C T r₀ W Y : ℝ) where
  a : 𝓞 K
  r : ℝ
  L : ℕ
  shape : WindowShape e A a r L
  balanced : ∃ ρ : ℝ, 0 < ρ ∧ ρ^dK = (Ideal.absNorm (Ideal.span {a}) : ℝ) ∧
    ‖timeMul e a‖ ≤ C*ρ ∧ ∀ v, ρ*‖v‖ ≤ C*‖timeMul e a v‖
  radius : r ∈ Set.Icc (T*r₀/2) (T*r₀)
  width : (L : ℝ) ∈ Set.Icc (W/2) W
  norm : (Ideal.absNorm (Ideal.span {a}) : ℝ) = Y

variable {A : EntropyWindow e R U} {C T r₀ W Y : ℝ}
    (Z : PrefixWindow e A C T r₀ W Y) {ρ : ℝ}

theorem PrefixWindow.factor (hC : 0 < C)
    (hρ : 0 < ρ) (hi : ∀ v, ρ*‖v‖ ≤ C*‖timeMul e Z.a v‖)
    {b m : ℝ} (hb : C*b ≤ ρ*m) (x : E) (hx : ‖x‖ ≤ b) :
    ∃ v, ‖v‖ ≤ m ∧ timeMul e Z.a v = x := by
  obtain ⟨v,hv⟩ := (timeMulEquiv e Z.shape.nonzero).surjective x
  rw [timeMulEquiv_apply] at hv
  refine ⟨v,(mul_le_mul_iff_right₀ hρ).mp ((hi v).trans ?_),hv⟩
  rw [hv]
  exact (mul_le_mul_of_nonneg_left hx hC.le).trans hb

theorem PrefixWindow.region (hC : 0 < C)
    (hρ : 0 < ρ) (hi : ∀ v, ρ*‖v‖ ≤ C*‖timeMul e Z.a v‖)
    {b : ℝ} (hb : C*b ≤ ρ*Z.r) : closedBall (0 : E) b ⊆ A.region := by
  rw [Z.shape.region]
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hx
  obtain ⟨v,hw,hv⟩ := Z.factor hC hρ hi hb x hx
  exact ⟨v,by rw [mem_closedBall,dist_zero_right]; exact hw,hv⟩

theorem PrefixWindow.sites (hC : 0 < C)
    (hρ : 0 < ρ) (hi : ∀ v, ρ*‖v‖ ≤ C*‖timeMul e Z.a v‖)
    {b : ℝ} (hb : C*b ≤ ρ*(Z.L-1:ℝ)) :
    ∀ x : 𝓞 K, ‖rawTime e x‖ ≤ b → ∃ i, A.site i = x := by
  intro x hx
  obtain ⟨v,hw,hv⟩ := Z.factor hC hρ hi hb _ hx
  exact Z.shape.inner x v hw hv

end SarnakK.OrdinaryLaw
