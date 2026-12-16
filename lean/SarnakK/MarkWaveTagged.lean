module

public import SarnakK.MarkWaveDeleteGrade
public import SarnakK.MarkWaveProjectReps
public import SarnakK.MarkWaveConjugate
public import SarnakK.HeckeBridgeCatalogues

/-!
# Central descent for a family of flags

The tag describes the remaining arithmetic hypotheses on the group,
its path filtration and its projection. The geometric bounds descend
with a factor two in the size parameter.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev
open scoped Classical BigOperators

theorem conjugate_mono {k s u : ℕ} (h : k ≤ u) :
    MarkWave.conjugateCost k s k ≤ MarkWave.conjugateCost u s u := by
  have h₁ : lawCost k s k ≤ lawCost u s u :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add h h)) (Nat.succ_le_succ h))
  exact Nat.mul_le_mul (Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₁ _)) h₁

namespace Lifting.Bundle

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {d n k s u v w i h L : ℕ} {P : Finset (𝓞 K)}

abbrev Tag (e : Coordinates K) (s : ℕ) :=
  ∀ {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G],
    ∀ {S : Bundle K G B} {d k : ℕ}, Flag e S d k s → ℕ → Prop

namespace Tag

def family (R : Tag e s) : Predicate K :=
  fun S n k => ∃ d, ∃ F : Flag e S d k s, R F n ∧ Representatives S.Γ (MarkWave.conjugateCost k s k)

def Closed (R : Tag e s) : Prop :=
  ∀ {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G],
  ∀ {S : Bundle K G B} {d n k : ℕ} (U : Flag e S (d+1) k s), R U n →
    let _ := U.line.quotientMap.quotMetric
    let _ := U.line.quotientMap.quot_isometric
    R (U.descend (show k ≤ 2*k by omega)) n

variable {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]
    {S : Bundle K G B} {R : Tag e s} (U : Flag e S (d+1) k s)
    (hR : R.Closed) (hu : R U n) (hr : Representatives S.Γ (MarkWave.conjugateCost k s k))
    (hS : Data R.family S n k)

include hR hu hr hS in
theorem data_down :
    let _ := U.line.quotientMap.quotMetric
    let _ := U.line.quotientMap.quot_isometric
    Data R.family U.down n (2*k) := by
  let _ := U.line.quotientMap.quotMetric
  let _ := U.line.quotientMap.quot_isometric
  have hk : k ≤ 2*k := by omega
  obtain ⟨m,hm,⟨a⟩⟩ := hS.bounded
  have hh := U.line.quotientMap.representatives hr (MarkWave.conjugateCost_pos _ _ _)
  exact ⟨⟨d,U.descend hk,hR U hu,hh.enlarge (conjugate_mono hk)⟩,
    ⟨m,hm.trans hk,⟨(U.line.quotientMap.sectionBound a).enlarge hk⟩⟩,
    S.reduce_base U.line U.kernel hS.base,
    fun he => (U.descend hk).injective ((U.descend hk).rank.symm.trans he)⟩

open Hecke
variable [∀ p, Fintype (PrimeAlphabet P p)]

include hR hu hr hS in
theorem central (hk : (k+1)^2 ≤ u) (hv : (2*k+1)^2 ≤ v)
    (a : Catalogue S e R.family n k i h (8*u) v w L (MarkWave.conjugateCost k s k) U.line P) :
    Nonempty (CentralStep S e R.family n k i h (8*u) v w L P) := by
  exact ⟨{
    Q := G ⧸ U.line.subgroup
    group := inferInstance
    metric := U.line.quotientMap.quotMetric
    right_invariant := U.line.quotientMap.quot_isometric
    T := U.down
    π := U.line.quotientMap
    quotient := U.quotient
    j := k
    a := 1
    M := MarkWave.conjugateCost k s k
    length := U.length
    short := by nlinarith
    metricLift := U.line.quotientMap.metric_lift
    down := ⟨2*k,by omega,data_down U hR hu hr hS,hv⟩
    reps := hr
    grades := U.grades
    constants := U.constant
    catalogue := a }⟩

end Tag
end Lifting.Bundle
end SarnakK.PrimeTransfer.MarkWave
