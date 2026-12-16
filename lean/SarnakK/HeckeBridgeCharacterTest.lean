module

public import SarnakK.HeckeBridgeCentralMetric
public import SarnakK.HeckeBridgeBundle

/-!
# A fixed central character on an arithmetic cube of the local group path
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

open Vertical AddCircle
local notation "𝕋" => AddCircle (1:ℝ)
variable {Γ : Subgroup G} {Λ : Subgroup H}

variable [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]
    {e : Coordinates K} {N u L j : ℕ} {F : ↥(cube e N) → G ⧸ Γ → ℝ}

/-- A quotient observable recorded on arbitrary group representatives. -/
structure CharacterTest (Z : CentralLine Γ) (k : ℤ) (u : ℕ) (ψ : G → ℂ) : Prop where
  unit : ∀ x, ‖ψ x‖ ≤ 1
  lattice : ∀ x g, g ∈ Γ → ψ (x*g) = ψ x
  character : ∀ (t : ℝ) x, ψ (Z.z t*x) = fourier k (t:𝕋) * ψ x
  lip : ∀ x y, ‖ψ x - ψ y‖ ≤ u * dist x y

theorem CentralLine.characterTest (Z : CentralLine Γ) (hz : Z.Length j)
    (h : Regular e N u Γ F) (v : ↥(cube e N)) (k : ℤ) :
    CharacterTest Z k u (fun x => Z.shift.project k (F v) (x : G ⧸ Γ)) where
  unit x := Z.shift.project_norm k (h.1 v) _
  lattice x g hg := congrArg _ (QuotientGroup.mk_mul_of_mem x hg)
  character t x := by
    rw [← Z.act_coe,Z.shift.character]
  lip x y := Z.project_lip hz h v x y k

open LiftScale
namespace Bundle
variable {P : Finset (𝓞 K)} {i h : ℕ} {d : ↥P} {r : PrimeAlphabet P d}
    {S : Bundle K G B} {Z : CentralLine S.Γ}
    {tests : Set (↥(cube e (2^i*h)) → G ⧸ S.Γ → ℝ)}
    {a : LiftProblem (cubeClasses e P (2^i*h))}
local notation "W" => Slice (cubeClasses e P (2^i*h)) d r

theorem extract_test (c : LiftProblem.Central (S.problem e (2^i*h) P tests) a)
    (hz : Z.Length j) (hs : c.shift = Z.shift) (hp : d.val ≠ 0)
    {F : ↥(cube e (2^i*h)) → G ⧸ S.Γ → ℝ} (hf : Regular e (2^i*h) u S.Γ F)
    {y : W → G ⧸ S.Γ} {l : 𝓞 K → G}
    (hy : ∀ v, y v = (l (address e (2^i*h) P d r v) : G ⧸ S.Γ))
    (hit : c.hit u L F y) :
    ∃ (k : ℤ) (q : ℕ) (v : W) (ψ : G → ℂ),
      k ≠ 0 ∧ |k| < (height u:ℤ) ∧ 0 < q ∧ q ≤ u ∧ CharacterTest Z k u ψ ∧
      (gain u:ℝ)⁻¹ < ‖𝔼 t : ↥(cube e L),
        ψ (l (address e (2^i*h) P d r v + q • t.val))‖ := by
  obtain ⟨k,hk,hk',q,hq,hq',v,T,hT,he⟩ := hit
  refine ⟨k,q,v,_,hk,hk',hq,hq',Z.characterTest hz hf v.val k,?_⟩
  have hv (t) : address e (2^i*h) P d r (T t) =
      address e (2^i*h) P d r v + q • t.val := hT.shift hp t
  simpa only [hs,hy,hv] using he

end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
