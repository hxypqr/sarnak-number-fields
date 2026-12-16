module

public import SarnakK.PhaseCount

/-!
# The loss from aligned edges in a subset of vertices
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Frequency
open MeasureTheory CompactFourier
open scoped Classical BigOperators ComplexConjugate

variable {Ω I J V B : Type} [MeasurableSpace Ω] [Fintype I] [Fintype B]
    {μ : Measure Ω} {A : Finset V} {E : Finset ((↥A × J) × (↥A × J))}
    {Y N C W e : ℝ}

variable {D : EdgeData μ I E Y N C W e} {a : B → ↥A → ℂ} {g : B → I → ℂ} {ε : ℝ}


theorem PacketInput.density (T : PacketInput D a g ε) (he : 2*e^2 ≤ ε^2)
    (h : Aligned D a g) (S : Finset ↥A) (hB : 0 < (Fintype.card B:ℝ)) :
    Y/N^2 * ((E.filter fun b => b.1.1 ∈ S ∧ b.2.1 ∈ S).card:ℝ) ≤
      4*(C/(Fintype.card B:ℝ)*(S.card:ℝ)^2 + ε^2*W*S.card) := by
  have hs := T.sum_bound he h S
  rw [packet_count] at hs
  apply le_of_mul_le_mul_left _ (show 0 < ((Fintype.card B:ℝ)/2)^2 by positivity)
  refine hs.trans_eq ?_
  field_simp
  ring

theorem PacketInput.full (T : PacketInput D a g ε) (he : 2*e^2 ≤ ε^2)
    (h : Aligned D a g) (hB : 0 < (Fintype.card B:ℝ)) :
    Y/N^2 * (E.card:ℝ) ≤
      4*(C/(Fintype.card B:ℝ)*(A.card:ℝ)^2 + ε^2*W*A.card) := by
  simpa using T.density he h Finset.univ hB

end SarnakK.Frequency
