module

public import SarnakK.HeckeBridgeProjectionPlanes

/-!
# Enlarging the projected transport table by one additive layer
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X" => F.space.coord

open Transport
variable {r q W C Z N V : ℕ} {x y : 𝓞 K → B}

variable [∀ p, Fintype (PrimeAlphabet P p)] {U H T : Subgroup (𝓞 K → B)}
    {price : ℕ → ℕ} {L' Y t : ℕ} {ρ : ℝ}

abbrev Stage (F : Flag e S d k s) (P : Finset (𝓞 K)) [∀ d, Fintype (PrimeAlphabet P d)]
    (i h u W : ℕ) (U H : Subgroup (𝓞 K → B)) (b : ℝ) :=
  Table (ratio K i) (restrict e (2^i*h) P) S.base
    (Admits S.image H (F.pack h u)) (Admits U H (F.pack h W))
    (Admits ⊤ U (F.pack (2^i*h) W)) W b

def Plane.step (a : Plane F P i h C price U T) (ht : H ≤ T)
    (ha : F.Arithmetic) (hc : Expansion e P i L') (hh : s+1 ≤ h)
    (hz : correctedSize dK k s L' W (price Y) ≤ Z) (hm : W * Y ≤ Z)
    (m : Stage F P i h u W U H ρ)
    (split : ∀ x, Nonempty (Splittings (ratio K i) a.M x
      (a.jet.sizes h (price W) (price W).factorial)
      (a.jet.sizes (2^i*h) Y Y.factorial) Y (t:ℝ)⁻¹)) :
    Stage F P i h u Z T H (ρ + W*(t:ℝ)⁻¹) := by
  let b (j : m.I) := (split _).some.table (a.bounds ha hc hh hz) ht (m.good j).inside
  have hleft : productSize k s W (price Y) ≤ Z := by
    unfold correctedSize at hz; dsimp only at hz; omega
  have hright : productSize k s (price Y) W ≤ Z := by
    unfold correctedSize at hz; dsimp only at hz; omega
  let R := Admits (⊤ : Subgroup (𝓞 K → B)) T (F.pack (2^i*h) Z)
  have hc' (p q : Pair (𝓞 K → B)) (hp : Admits ⊤ U (F.pack (2^i*h) W) S.base p)
      (hq : Admits U T (F.pack (2^i*h) (price Y)) (p.modify S.base) q) :
      R S.base (p.combine q) := by
    exact ⟨trivial,trivial,pack_smooth (ha.smooth_mul hp.small hq.small) hleft,
      pack_increase (ha.rational_mul hq.rat hp.rat) hright,
      by rw [Pair.combine_modify]; exact hq.inside⟩
  exact (m.compose b (ratio_pos _).le (by positivity) hc').relax hm le_rfl
    (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h)

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
