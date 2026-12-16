module

public import SarnakK.HeckeBridgeSubstitute
public import SarnakK.HeckeBridgeDescent
public import SarnakK.HeckeBridgeHit
public import SarnakK.MarkWaveLattice

/-!
# Orbit families in right-lattice quotients and lifts over a fixed base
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

variable {e : Coordinates K} {P : Finset (𝓞 K)} {N : ℕ}
    {d : ↥P} {r : PrimeAlphabet P d}
local notation "W" => Slice (cubeClasses e P N) d r

def site (b p : 𝓞 K) (t : 𝓞 K) := b + p*t

abbrev origin (e : Coordinates K) (N : ℕ) (P : Finset (𝓞 K))
    (d : ↥P) (r : PrimeAlphabet P d) :=
  rowOrigin (cubePoints e N) d.val r

abbrev address (e : Coordinates K) (N : ℕ) (P : Finset (𝓞 K))
    (d : ↥P) (r : PrimeAlphabet P d) :=
  sliceShift P (cubePoints e N) d r

theorem site_address (hp : d.val ≠ 0) (v : W) :
    site (origin e N P d r) d.val (address e N P d r v) = v.val.val := by
  obtain ⟨w,hw,hw'⟩ := rowOrigin_exists (cubePoints e N) d.val r v.property
  unfold site address sliceShift rowDisplacement origin
  rw [hw]
  have hh : d.val ∣ cubePoints e N v.val - cubePoints e N w :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
      (show latticeClass d.val (cubePoints e N v.val) = _ from v.property.trans hw'.symm))
  obtain ⟨t,ht⟩ := hh
  rw [ht,quotient_mul hp,← ht,add_sub_cancel]

/-- `paths` records the group of polynomial trajectories, with the
filtration already imposed. Each base equation is on the entire lattice. -/
structure Bundle (K G B : Type) [Field K] [Group G] [Group B] where
  Γ : Subgroup G
  φ : G →* B
  paths : Subgroup (𝓞 K → G)
  base : 𝓞 K → B
  rank : ℕ

namespace Bundle

def problem (S : Bundle K G B) (e : Coordinates K) (N : ℕ)
    (P : Finset (𝓞 K)) (tests : Set (↥(cube e N) → G ⧸ S.Γ → ℝ)) :
    LiftProblem (cubeClasses e P N) where
  X := G ⧸ S.Γ
  tests := tests
  orbit := {x | ∃ f ∈ S.paths, (∀ n, S.φ (f n) = S.base n) ∧
    ∀ v, x v = (f v.val : G ⧸ S.Γ)}
  rows d r := {y | ∃ l ∈ S.paths,
    (∀ t, S.φ (l t) = S.base (site (origin e N P d r) d.val t)) ∧
    ∀ v, y v = (l (address e N P d r v) : G ⧸ S.Γ)}
  rank := S.rank

theorem unique {S : Bundle K G B} (tests : Set (↥(cube e N) → G ⧸ S.Γ → ℝ))
    (hi : Function.Injective S.φ) (hp : ∀ d : ↥P, d.val ≠ 0)
    {f : 𝓞 K → G} (hf : f ∈ S.paths) (he : ∀ n, S.φ (f n) = S.base n) :
    (S.problem e N P tests).UniqueRow := by
  refine ⟨_,⟨f,hf,he,fun _ => rfl⟩,?_⟩
  rintro d r y ⟨l,_,hl,h⟩ v
  have h₁ := hl (address e N P d r v)
  rw [site_address (hp d),← he] at h₁
  exact (h v).trans (congrArg QuotientGroup.mk (hi h₁))

end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
