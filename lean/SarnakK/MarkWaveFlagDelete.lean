module

public import SarnakK.MarkWaveArithmetic

/-!
# The coordinate embedding and the zero section of a flag quotient
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open NumberField Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]
    {S : Bundle K G B} {d k s : ℕ}
    (U : Bundle.Flag e S (d+1) k s)

local notation "π" => U.line.quotientMap.π
local notation "Q" => G ⧸ U.line.subgroup
omit [IsIsometricSMul Gᵐᵒᵖ G] in
def shortCoord : Q ≃ (U.I ⊕ Fin d → ℝ) := U.quotientCoord.trans
  (Equiv.sumArrowEquivProdArrow U.I (Fin d) ℝ).symm

def indices : U.I ⊕ Fin d → U.space.I := Sum.map id Fin.castSucc

omit [IsIsometricSMul Gᵐᵒᵖ G] in
theorem indices_inj : Function.Injective U.indices := Function.injective_id.sumMap (Fin.castSucc_injective d)

omit [IsIsometricSMul Gᵐᵒᵖ G] in
theorem projected_coord (x : G) (i : U.I ⊕ Fin d) :
    U.space.coord x (U.indices i) = U.shortCoord (π x) i := by
  rcases i with i|i
  · change (U.coord x).1 i = (U.quotientCoord (π x)).1 i
    rw [U.quotientCoord_apply]
    rfl
  change (U.coord x).2 i.castSucc = (U.quotientCoord (π x)).2 i
  rw [U.quotientCoord_apply]
  rfl

omit [IsIsometricSMul Gᵐᵒᵖ G] in
theorem projected_norm (x : G) : ‖U.shortCoord (π x)‖ ≤ ‖U.space.coord x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [← U.projected_coord]
  exact norm_le_pi_norm _ _

omit [IsIsometricSMul Gᵐᵒᵖ G] in
theorem projected_lift (x : Q) :
    ∃ a : G, π a = x ∧ ∀ j, j ∉ Set.range U.indices → U.space.coord a j = 0 := by
  refine ⟨U.fill (U.quotientCoord x),U.quotientCoord.symm_apply_apply x,?_⟩
  rintro (j|j) hj
  · exact (hj ⟨.inl j,rfl⟩).elim
  change (U.coord (U.fill _)).2 j = 0
  rw [U.fill_coord]
  revert hj
  refine Fin.lastCases ?_ (fun i h => (h ⟨.inr i,rfl⟩).elim) j
  intro _
  simp only [Fin.snoc_last]

omit [IsIsometricSMul Gᵐᵒᵖ G] in
theorem projected_lift_norm (x : Q) :
    ∃ a : G, π a = x ∧ ‖U.space.coord a‖ ≤ ‖U.shortCoord x‖ := by
  obtain ⟨a,rfl,ha⟩ := U.projected_lift x
  refine ⟨a,rfl,(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_⟩
  intro i
  by_cases hi : i ∈ Set.range U.indices
  · obtain ⟨j,rfl⟩ := hi
    rw [U.projected_coord]
    exact norm_le_pi_norm _ _
  rw [ha _ hi,norm_zero]
  exact norm_nonneg _

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
