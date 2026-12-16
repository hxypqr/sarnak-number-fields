module

public import SarnakK.HeckeBridgeNormalizeTest
public import SarnakK.HeckeBridgeCentralBundle

/-!
# The fixed-character test implied by a hit of a central quotient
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

/-- The integer orbit starts at the identity. The cube average is
over the translated index box with each coordinate in [1,L]. -/
def Signal (S : Bundle K G B) (e : Coordinates K) (Z : CentralLine S.Γ)
    (L M u : ℕ) (g : 𝓞 K → G) : Prop :=
  g ∈ S.paths ∧ g 0 = 1 ∧ ∃ (m : ℤ) (ψ : G → ℂ),
    m ≠ 0 ∧ |m| < (height u:ℤ) ∧ CharacterTest Z m (u*M) ψ ∧
      (gain u:ℝ)⁻¹ < ‖cubeMean e L ψ g‖

variable {Z : CentralLine S.Γ}

theorem extract_signal {p : LiftProblem (cubeClasses e P (2^i*h))}
    (c : LiftProblem.Central (S.problem e (2^i*h) P tests) p)
    (hz : Z.Length j) (hs : c.shift = Z.shift)
    (hrep : Representatives S.Γ M) (hg : HasGrades e S.paths)
    (hc : ∀ x, (fun _ => x) ∈ S.paths) (hp : d.val ≠ 0)
    (hf : Regular e (2^i*h) u S.Γ F)
    {y : W → G ⧸ S.Γ} {l : 𝓞 K → G} (hl : l ∈ S.paths)
    (hy : ∀ v, y v = (l (address e (2^i*h) P d r v) : G ⧸ S.Γ))
    (hit : c.hit u L F y) :
    ∃ (q : ℕ) (v : W) (a : G), ∃ z ∈ S.Γ, 0 < q ∧ q ≤ u ∧ dist 1 a ≤ M ∧
      S.Signal e Z L M u
        (renormalize l a z (pivot e (address e (2^i*h) P d r v) q) q) := by
  obtain ⟨m,q,v,ψ,hm,hm',hq,hq',hψ,he⟩ := extract_test c hz hs hp hf hy hit
  obtain ⟨a,z,hz',ha,h,hg',h₁,h₂⟩ := normalized_test hrep hg hc hl hψ _ he
  exact ⟨q,v,a,z,hz',hq,hq',ha,hg',h₁,m,_,hm,hm',h,h₂⟩

end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
