module

public import SarnakK.HeckeBridgeLiftCosts
public import SarnakK.MarkWaveClass

/-!
# Subgroup candidates and the uniform transport cost for a single prime slice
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


/-- One entry in the finite subgroup list. The base of T, its scaled
lattice and all geometric costs are chosen independently of the test,
the individual local path, and the residue classes. -/
structure Alternative (S : Bundle K G B) where
  H : Type
  [group : Group H]
  [metric : PseudoMetricSpace H]
  [right_invariant : IsIsometricSMul Hᵐᵒᵖ H]
  T : Bundle K H B
  ι : H →* G
  inc : Inclusion T S ι
  smaller : T.rank < S.rank
  I : Type
  J : Type
  X : G → I → ℝ
  Y : H → J → ℝ
  M : ℕ
  D : ℕ
  degree : ℕ
  q : ℕ
  L : ℕ
  pos : 0 < M
  contains : Contains X S.Γ M
  lattice : T.Γ = scaledLattice Y (latticeStep M D degree q)

attribute [instance] Alternative.group Alternative.metric Alternative.right_invariant

namespace Alternative
variable (A : Alternative S) {n k v w : ℕ}

def modulus := inversePeriod A.M A.D A.degree A.q
def cost (k : ℕ) := subgroupCost A.M A.D A.degree A.q k A.L

def child (e : Coordinates K) (P : Finset (𝓞 K)) (N k : ℕ) :=
  A.T.problem e N P (regularTests e N (A.cost k) A.T.Γ)

structure Bounded (C : Predicate K) (n k v w : ℕ) : Prop where
  small : A.modulus ≤ w
  data : ∃ j, A.cost k ≤ j ∧ Data C A.T n j ∧ (j+1)^2 ≤ v

variable [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]

omit [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G] in
theorem Bounded.holds {C : Predicate K}
    (hb : A.Bounded C n k v w) (hp : ∀ d : ↥P, d.val ≠ 0) :
    (Kernel e C).holds (A.child e P N k) n v := by
  obtain ⟨j,hj,h,hj'⟩ := hb.data
  exact h.holds hp (fun F (hf : Regular e N (A.cost k) A.T.Γ F) => hf.mono hj) hj'

def Realizes (e : Coordinates K) (N : ℕ) (p b : 𝓞 K) (l : 𝓞 K → G) : Prop :=
  ∃ E R ε γ α f ρ, Correction A.T S A.ι p b E R ε γ α f ρ ∧
    (∀ t, l t = ε t * A.ι (f t) * γ t) ∧ SmoothLeft e N A.L E A.ι ∧
    RationalFactors A.D A.degree A.q A.X A.Y A.ι R γ ρ

theorem pulls (hp : d.val ≠ 0) (hF : Regular e N k S.Γ F)
    {l : 𝓞 K → G} {y : W → G ⧸ S.Γ}
    (hy : ∀ v, y v = (l (address e N P d r v) : G ⧸ S.Γ))
    (hr : A.Realizes e N d.val (origin e N P d r) l)
    (hi : 0 < A.modulus → ∃ a, ResidueInverse d.val A.modulus a) :
    (S.problem e N P tests).PullsFrom (A.child e P N k) F y := by
  obtain ⟨E,R,ε,γ,α,f,ρ,c,h,hs,hq⟩ := hr
  obtain ⟨a,ha⟩ := hi (inversePeriod_pos A.pos hq.laws.pos hq.pos)
  exact subgroup_lift c hp (fun v => (hy v).trans (congrArg QuotientGroup.mk (h _)))
    A.contains A.pos hs hq ha A.lattice hF

end Alternative
end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
