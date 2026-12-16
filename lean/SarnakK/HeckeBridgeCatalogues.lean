module

public import SarnakK.HeckeBridgeKernelFactor

/-!
# Uniform subgroup catalogues suffice for kernel induction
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
open Hecke LiftScale
variable {e : Coordinates K} {P : Finset (𝓞 K)}
    {d : ↥P} {r : PrimeAlphabet P d} {i h u v w k n L M j a : ℕ}
    {S : Bundle K G B} {T : Bundle K H B}
    {tests : Set (↥(cube e (2^i*h)) → G ⧸ S.Γ → ℝ)}
    {F : ↥(cube e (2^i*h)) → G ⧸ S.Γ → ℝ}
local notation "W" => Slice (cubeClasses e P (2^i*h)) d r
variable [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]

/-- Data attached to a central quotient before choosing a test family.
The modulus bound w need not be the same as the size of a child. -/
structure CentralStep (S : Bundle K G B) (e : Coordinates K) (C : Predicate K)
    (n k i h u v w L : ℕ) (P : Finset (𝓞 K)) [∀ d, Fintype (PrimeAlphabet P d)] where
  Q : Type
  [group : Group Q]
  [metric : PseudoMetricSpace Q]
  [right_invariant : IsIsometricSMul Qᵐᵒᵖ Q]
  T : Bundle K Q B
  π : CentralMap S.Γ T.Γ
  quotient : QuotientData S T π
  j : ℕ
  a : ℕ
  M : ℕ
  length : π.line.Length j
  short : k*j ≤ u
  metricLift : π.MetricLift a
  down : ∃ k', k*(1+a) ≤ k' ∧ Data C T n k' ∧ (k'+1)^2 ≤ v
  reps : Representatives S.Γ M
  grades : HasGrades e S.paths
  constants : ∀ x, (fun _ => x) ∈ S.paths
  catalogue : Catalogue S e C n k i h u v w L M π.line P

attribute [instance] CentralStep.group CentralStep.metric CentralStep.right_invariant

def Catalogues (e : Coordinates K) (C : Predicate K) (A : BallSupply K) : Prop :=
  ∀ u D : ℕ → ℕ, TowerBound u → TowerBound D → (∀ n, 0 < u n) →
    ∃ v w t : ℕ → ℕ, TowerBound v ∧ TowerBound w ∧ TowerBound t ∧ ∀ n i : ℕ, t n ≤ i →
      ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ c : ℝ} {h L : ℕ},
      A.Cell i ξ c P → SideRange i h → h ≤ D n * L → t n ≤ L → 0 < L →
      ∀ {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G],
      ∀ (S : Bundle K G B) (k : ℕ), Data C S n k → (k+1)^2 ≤ u n → 0 < S.rank →
        Nonempty (CentralStep S e C n k i h (8*u n) (v n) (w n) L P)

variable {C : Predicate K} {A : BallSupply K}

theorem Catalogues.descent (h : Catalogues e C A) : (Kernel e C).Descent A := by
  intro u D hu hD hp
  obtain ⟨v,w,t,hv,hw,ht,hs⟩ := h u D hu hD hp
  obtain ⟨b,hb,hb'⟩ := inverses_tower K hw
  refine ⟨v,_,hv,ht.maximum hb,?_⟩
  rintro n i hi P _ ξ c h L hc hh hL p ⟨G,B,_,_,_,_,S,tests,k,rfl,hq,hS,hf,hk⟩ hr
  obtain ⟨hit,hib⟩ := max_le_iff.mp hi
  obtain ⟨a⟩ := hs n i hit hc hh hL.ratio ((le_max_left _ _).trans hL.large)
    hL.pos S k hS hk hr
  have hk' : k ≤ u n := (Nat.le_succ _).trans
    ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans hk)
  exact ⟨makeFactor a.quotient a.length a.metricLift a.short a.down a.reps a.grades a.constants
    a.catalogue hq (hb' n i hib hc) hf (by omega)⟩

end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
