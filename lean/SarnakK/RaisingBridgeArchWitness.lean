module

public import SarnakK.RaisingBridgeBoxFamily
public import SarnakK.RaisingBridgePeriods
public import SarnakK.CharBridgePhase

/-!
# Significant correlations after reduction to a common character

The common budget controls periods, cutoffs and oscillation. The
height exponent of the common character is independent of this budget.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Frequency

def CommonPhase (α : 𝓞 K → ℂ) (X : ℝ) (R : ℕ) : Prop :=
  ∃ (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ),
    (∀ y, ‖(σ y:ℂ)-1‖ ≤ X^R*‖y.val.val-1‖) ∧ |t| ≤ X^R ∧ α = archPhase σ t

structure SlowFactor {ι : Type} (I : ι → Set (𝓞 K)) (g : ι → 𝓞 K → ℂ)
    (H D : ℝ) : Prop where
  unit : ∀ i, ∀ n ∈ I i, ‖g i n‖ ≤ 1
  lip : ∀ i, ∀ n ∈ I i, ∀ y ∈ I i,
    ‖g i y - g i n‖ ≤ D/H * ‖arch K y - arch K n‖

def windowTotal {ι : Type} [Fintype ι] (I : ι → Set (𝓞 K)) (L X : ℝ)
    (f : 𝓞 K → ℂ) (ψ g : ι → 𝓞 K → ℂ) : ℝ :=
  ∑ i, ‖∑ n ∈ (annulus K (2*L) X).filter (fun n => n ∈ I i), f n * ψ i n * g i n‖

def ArchWitness (e : Coordinates K) (f : 𝓞 K → ℂ) (L X H B c : ℝ) (D R : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → 𝓞 K) (I : ι → Set (𝓞 K)) (k : ℕ),
    k ≤ D ∧ CutWindows e x I L X H B c k ∧
    ∃ (α : 𝓞 K → ℂ) (ψ g : ι → 𝓞 K → ℂ), CommonPhase α X R ∧
      WindowPeriod ψ D ∧ SlowFactor I g H D ∧
      X^dK/(D:ℝ) ≤ windowTotal I L X (fun n => f n * α n) ψ g

end SarnakK.PrimeTransfer
