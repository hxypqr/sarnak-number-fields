module

public import SarnakK.HeckeBridgeCentralMetric
public import SarnakK.HeckeBridgeSubgroupLift

/-!
# The quotient branch for a central line in the kernel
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

open Vertical

/-- Projection of filtered paths and a section on the path group,
with no need to pick a continuous section on the lattice quotient. -/
structure QuotientData (S : Bundle K G B) (T : Bundle K H B)
    (c : CentralMap S.Γ T.Γ) : Prop where
  projection : ∀ x, T.φ (c.π x) = S.φ x
  base : T.base = S.base
  forward : ∀ f ∈ S.paths, c.π ∘ f ∈ T.paths
  sectionPath : ∀ f ∈ T.paths, ∃ g ∈ S.paths, ∀ n, c.π (g n) = f n
  constants : ∀ t, (fun _ => c.line.z t) ∈ S.paths
  smaller : T.rank < S.rank

namespace QuotientData
variable {c : CentralMap S.Γ T.Γ} (h : QuotientData S T c)
include h

theorem translate {x : ↥(cube e N) → G ⧸ S.Γ}
    (hx : x ∈ (S.problem e N P tests).orbit) (t : AddCircle (1:ℝ)) :
    (fun v => c.line.shift.act t (x v)) ∈ (S.problem e N P tests).orbit := by
  obtain ⟨f,hf,hφ,he⟩ := hx
  obtain ⟨a,rfl,_⟩ := circle_representative t
  refine ⟨(fun _ => c.line.z a)*f,S.paths.mul_mem (h.constants a) hf,?_,?_⟩
  · intro n
    have ha : S.φ (c.line.z a) = 1 := by
      rw [← h.projection,(c.kernel _).mpr ⟨a,rfl⟩,map_one]
    rw [Pi.mul_apply,map_mul,ha,one_mul,hφ]
  intro v
  exact (congrArg (c.line.shift.act (a:AddCircle (1:ℝ))) (he v)).trans (c.line.act_coe a _)

theorem lift {x : ↥(cube e N) → H ⧸ T.Γ} (hx : x ∈ (T.problem e N P tests').orbit) :
    ∃ y ∈ (S.problem e N P tests).orbit, ∀ v, c.proj (y v) = x v := by
  obtain ⟨f,hf,hφ,he⟩ := hx
  obtain ⟨g,hg,hs⟩ := h.sectionPath f hf
  refine ⟨fun v => (g v.val : G ⧸ S.Γ),⟨g,hg,?_,fun _ => rfl⟩,?_⟩
  · intro n
    rw [← h.projection,hs,hφ,h.base]
  intro v
  exact (congrArg QuotientGroup.mk (hs v.val)).trans (he v).symm

theorem row {y : W → G ⧸ S.Γ} (hy : y ∈ (S.problem e N P tests).rows d r) :
    (fun v => c.proj (y v)) ∈ (T.problem e N P tests').rows d r := by
  obtain ⟨f,hf,hφ,he⟩ := hy
  refine ⟨_,h.forward f hf,?_,?_⟩
  · intro t
    rw [Function.comp_apply,h.projection,hφ,h.base]
  intro v
  exact congrArg c.proj (he v)

variable [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G] [PseudoMetricSpace H]
    {L M u : ℕ}

def central (h : QuotientData S T c) (e : Coordinates K) (P : Finset (𝓞 K)) (N : ℕ)
    (hz : c.line.Length L) (hm : c.MetricLift M)
    {tests : Set (↥(cube e N) → G ⧸ S.Γ → ℝ)}
    (hF : ∀ F ∈ tests, Regular e N u S.Γ F) :
    LiftProblem.Central (S.problem e N P tests)
      (T.problem e N P (regularTests e N (u*(1+M)) T.Γ)) where
  shift := c.line.shift
  L := (u:ℝ)*L
  L_nonneg := by positivity
  continuous F hf := c.line.continuous hz (hF F hf)
  variation F hf v x t :=
    (le_abs_self _).trans ((c.line.motion hz (hF F hf) v x t).trans
      (mul_le_mul_of_nonneg_left (circle_norm_le t) (by positivity)))
  quot := c.proj
  test F hf := ⟨_,c.regular hz hm (hF F hf),fun v => c.descend_proj (F v)⟩
  local_proj _ _ _ hy := h.row hy
  lift _ hx := h.lift hx
  translate _ hx := h.translate hx
  smaller := h.smaller

end QuotientData
end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
