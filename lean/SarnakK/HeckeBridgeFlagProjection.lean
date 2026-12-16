module

public import SarnakK.HeckeBridgeLiftSelection
public import SarnakK.MarkWaveFlag

/-!
# Interpolation uniqueness and a zero-kernel section for flagged projections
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


open Malcev
namespace Flag
variable [PseudoMetricSpace G] {m k s : ℕ} (U : Flag e S m k s)

include U in
theorem unique_projection : S.UniqueProjection := by
  intro p b f g hp hf hg he
  funext n
  apply (U.projection _ _).mpr
  funext j
  have h := ((U.graded f).mp hf).1 j
  have h' := ((U.graded g).mp hg).1 j
  exact congrFun (h.along.unique h'.along hp (b := b)
    (fun t => congrFun ((U.projection _ _).mp (he t)) j)) n

def sectionAt (x : G) : G := U.coord.symm ((U.coord x).1,0)

theorem sectionAt_coord (x : G) : U.coord (U.sectionAt x) = ((U.coord x).1,0) :=
  U.coord.apply_symm_apply _

theorem sectionAt_projection (x : G) : S.φ (U.sectionAt x) = S.φ x :=
  by rw [U.projection,U.sectionAt_coord]

theorem sectionAt_path {f : 𝓞 K → G} (hf : f ∈ S.paths) :
    U.sectionAt ∘ f ∈ S.paths := by
  rw [U.graded]
  simp only [Function.comp_apply,sectionAt_coord]
  exact ⟨((U.graded f).mp hf).1,fun _ => Terms.Spans.raise (d := 0) (Terms.spans_const e 0) (Nat.zero_le _)⟩

theorem sectionAt_lift {a : 𝓞 K → B} (ha : a ∈ S.image) :
    ∃ f ∈ S.paths, (∀ n, S.φ (f n) = a n) ∧ ∀ n, (U.coord (f n)).2 = 0 := by
  obtain ⟨f,hf,he⟩ := ha
  exact ⟨_,U.sectionAt_path hf,fun n => (U.sectionAt_projection _).trans (he n),
    fun n => congrArg Prod.snd (U.sectionAt_coord _)⟩

end Flag
end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
