module

public import SarnakK.HeckeBridgeMetric
public import SarnakK.HeckeBridgeRationalFactors

/-!
# A subgroup lift after transport, with explicit period and regularity bounds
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

namespace Bundle
variable {e : Coordinates K} {P : Finset (𝓞 K)} {N : ℕ}
    {d : ↥P} {r : PrimeAlphabet P d}
    {S : Bundle K G B} {T : Bundle K H B}
    {ι : H →* G} {E R : 𝓞 K → G}
    {tests : Set (↥(cube e N) → G ⧸ S.Γ → ℝ)}
    {tests' : Set (↥(cube e N) → H ⧸ T.Γ → ℝ)}
    {F : ↥(cube e N) → G ⧸ S.Γ → ℝ}
local notation "W" => Slice (cubeClasses e P N) d r

variable [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G] [PseudoMetricSpace H]
    {I J : Type} {X : G → I → ℝ} {Y : H → J → ℝ} {D j M q u L : ℕ}
    {ε γ : 𝓞 K → G} {α f ρ : 𝓞 K → H} {a : 𝓞 K}

/-- The period cost entering the modular inverse. -/
def inversePeriod (M D j q : ℕ) := period M D j (errorCost D j q)

/-- A single lattice step for all admissible right factors. -/
def latticeStep (M D j q : ℕ) :=
  M * conjugateCost D j D j (extensionCost D j q)

def subgroupCost (M D j q u L : ℕ) :=
  testCost u L (period M D j (extensionCost D j q))

def regularTests (e : Coordinates K) (N u : ℕ) (Γ : Subgroup G) :=
  {F | Regular e N u Γ F}

theorem subgroup_lift {y : W → G ⧸ S.Γ}
    (c : Correction T S ι d.val (origin e N P d r) E R ε γ α f ρ)
    (hp : d.val ≠ 0)
    (hy : ∀ v, y v = QuotientGroup.mk
      (ε (address e N P d r v) * ι (f (address e N P d r v)) * γ (address e N P d r v)))
    (hΓ : Contains X S.Γ M) (hm : 0 < M)
    (hs : SmoothLeft e N L E ι)
    (hr : RationalFactors D j q X Y ι R γ ρ)
    (ha : ResidueInverse d.val (inversePeriod M D j q) a)
    (hΛ : T.Γ = scaledLattice Y (latticeStep M D j q))
    (hF : Regular e N u S.Γ F) :
    (S.problem e N P tests).PullsFrom
      (T.problem e N P (regularTests e N (subgroupCost M D j q u L) T.Γ)) F y := by
  let Z := adjustedRight ι d.val (origin e N P d r) a R γ ρ
  have hc (n) : Compatible ι T.Γ S.Γ (Z n) := by
    rw [hΛ]
    exact hr.compatible hΓ _
  refine c.pulls hp hy ha (hr.error_period hΓ) hc ?_
  exact hF.substitution hs hc
    (period_pos hm hr.laws.pos (extensionCost_pos hr.laws.pos hr.pos))
    (hr.extension_period hΓ)

end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
