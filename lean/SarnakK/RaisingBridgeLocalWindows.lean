module

public import SarnakK.RaisingBridgeDisplace

/-!
# Finite windows for freezing short tests

The exceptional set contains sites on either side of each boundary.
Its size is measured on the full archimedean scale.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open MarkWave OrdinaryLaw Frequency
local notation "J" => Fin (Module.finrank ℚ K)

variable {ι : Type}

structure LocalWindows [Fintype ι] (I : ι → Set (𝓞 K)) (L X H C : ℝ) : Prop where
  inside : ∀ i, I i ⊆ ↑(annulus K (2*L) X)
  overlap : ∀ n, ((Finset.univ.filter fun i => n ∈ I i).card:ℝ) ≤ C
  boundary : ∀ η : ℝ, 0 ≤ η → η ≤ 1 → ∃ E : Finset (𝓞 K),
    (E.card:ℝ) ≤ C*(η+H⁻¹)*X^dK ∧
    ∀ n ∉ E, ∀ y, ‖arch K y - arch K n‖ ≤ η*H → ∀ i, (n ∈ I i ↔ y ∈ I i)

structure CutWindows (e : Coordinates K) (x : ι → 𝓞 K) (I : ι → Set (𝓞 K))
    (L X H B c : ℝ) (k : ℕ) : Prop where
  centre : ∀ i, x i ∈ annulus K L X
  apart : ∀ i j, i ≠ j → ∃ l, c*H ≤ |(e (x i - x j) l : ℝ)|
  region : ∀ i, CutRegion k (I i)
  sites : ∀ i, ∀ n ∈ I i, n-x i ∈ centredBox e (B*H)

theorem box_le_iff (e : Coordinates K) {r : ℝ} (hr : 0 ≤ r) (x : 𝓞 K) :
    x ∈ centredBox e r ↔ ∀ i, |(e x i:ℝ)| ≤ r := by
  rw [mem_centredBox]
  refine forall_congr' fun i => ?_
  rw [Nat.le_floor_iff hr]
  simp

end SarnakK.PrimeTransfer
