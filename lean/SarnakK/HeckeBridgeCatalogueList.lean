module

public import SarnakK.HeckeBridgeTransportLifts
public import SarnakK.HeckeBridgeKernelFactor
public import SarnakK.HeckeBridgeRestore

/-!
# A uniform catalogue from normalized factorizations and projected transport lists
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

open Transport

/-- The estimates for the change of variables from a positive
integer cube to the original local path. -/
structure Rescaling (S : Bundle K G B) (e : Coordinates K) (P : Finset (𝓞 K)) (N u : ℕ) (good : G → Prop)
    (s t : Sizes (𝓞 K → G)) : Prop where
  smooth : ∀ q : ℕ, 0 < q → q ≤ u → ∀ d r, ∀ x : Slice (cubeClasses e P N) d r,
    ∀ a : G, good a → ∀ ε ∈ S.paths, s.smooth ε →
    ∀ E ∈ S.paths, (∀ y, E (pivot e (address e N P d r x) q + (q:𝓞 K)*y) = a * ε y) →
      t.smooth E
  rat : ∀ q : ℕ, 0 < q → q ≤ u → ∀ b : 𝓞 K, ∀ z ∈ S.Γ,
    ∀ γ ∈ S.paths, s.rational γ →
    ∀ R ∈ S.paths, (∀ y, R (b + (q:𝓞 K)*y) = γ y * z) → t.rational R

variable [∀ d, Fintype (PrimeAlphabet P d)] {C : Predicate K}
    {Z : CentralLine S.Γ} {s : Sizes (𝓞 K → G)}

/-- Each entry stores one subgroup and its own list of global bases.
Every list is chosen before the prime label and its residue class. -/
structure ProjectedList (S : Bundle K G B) (e : Coordinates K) (C : Predicate K)
    (s : Sizes (𝓞 K → G)) (n k i h u v w : ℕ) (good : G → Prop) (P : Finset (𝓞 K))
    [∀ d, Fintype (PrimeAlphabet P d)] where
  a : Alternative S
  graded : HasGrades e a.T.paths
  t : Sizes (𝓞 K → G)
  p : Sizes (𝓞 K → B)
  q : Sizes (𝓞 K → B)
  r : Sizes (𝓞 K → B)
  scale : Rescaling S e P (2^i*h) u good s t
  geo : a.Bounds e P (2^i*h) t p q r
  bound : ℝ
  count : ℕ
  tab : BaseList S a.T e P (2^i*h) p q r (ratio K i) bound count
  size : ∀ j, (a.rebase ((tab.value j).modify S.base)).Bounded C n k v w

variable {I : Type} [Fintype I]

def catalogue_of_lists {good : G → Prop} {m : ℕ}
    (J : I → ProjectedList S e C s n k i h u v w good P)
    (hm : M ≤ m) (hreps : ∀ y, ∃ a, ∃ z ∈ S.Γ, y = a*z ∧ good a ∧
      ∀ x y, dist (a*x) (a*y) ≤ m * dist x y)
    (hp : ∀ d : ↥P, d.val ≠ 0) (hc : ∀ x, (fun _ => x) ∈ S.paths)
    (hcard : ∑ j, (J j).count ≤ v) (hb : ∑ j, (J j).bound ≤ (u:ℝ)⁻¹)
    (hfactor : ∀ g, S.Signal e Z L m u g → ∃ j, (J j).a.Factors s g) :
    Catalogue S e C n k i h u v w L M Z P := by
  let X := Σ j, (J j).tab.I
  let σ : X ≃ Fin (Fintype.card X) := Fintype.equivFin _
  let A (x : X) := (J x.1).a.rebase (((J x.1).tab.value x.2).modify S.base)
  refine ⟨_,?_,fun i => A (σ.symm i),fun i => (J _).size (σ.symm i).2,
    fun d r => ∃ j, (J j).tab.exceptional d r,?_,?_⟩
  · unfold X
    rw [Fintype.card_sigma]
    exact (Finset.sum_le_sum (fun j _ => (J j).tab.card)).trans hcard
  · exact (density_union (ratio_pos i).le (fun j => (J j).tab.exceptional)).trans
      ((Finset.sum_le_sum (fun j _ => (J j).tab.budget)).trans hb)
  intro d r he l hl hφ q hq hq' x hall
  obtain ⟨a,z,hz,heq,ha,hlip⟩ := hreps (l (pivot e (address e (2^i*h) P d r x) q))
  have hsig := hall a z hz heq m hm hlip
  obtain ⟨j,ε,hε,γ,hγ,f,hf,hs,hr,h⟩ := hfactor _ hsig
  obtain ⟨E,hE,R,hR,g,hg,ht,hg'⟩ := restore_factors (J j).a.inc
    (J j).geo.graded (J j).graded hc hl hq hε hγ hf h
  have h₁ := (J j).scale.smooth q hq hq' d r x a ha ε hε hs E hE ht.left
  have h₂ := (J j).scale.rat q hq hq' _ z hz γ hγ hr R hR ht.right
  obtain ⟨k,hk⟩ := (J j).a.realize_table (J j).geo (J j).tab (hp d)
    (fun h => he ⟨j,h⟩) hφ ⟨E,hE,R,hR,g,hg,h₁,h₂,hg'⟩
  refine ⟨σ ⟨j,k⟩,?_⟩
  rw [σ.symm_apply_apply]
  exact hk

end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
