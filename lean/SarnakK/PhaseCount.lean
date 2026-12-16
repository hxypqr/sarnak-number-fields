module

public import SarnakK.PhaseEstimate

/-!
# An aligned edge set loses the reciprocal of the number of test frequencies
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


open Overlap

theorem PacketInput.sum_bound (T : PacketInput D a g ε) (he : 2*e^2 ≤ ε^2)
    (h : Aligned D a g) (S : Finset ↥A) :
    ((Fintype.card B:ℝ)/2)^2 * (Y/N^2 * (∑ x ∈ S, ∑ y ∈ S,
      (edgeCount E (fun s => s.1.val) x.val y.val : ℝ))) ≤
      (Fintype.card B:ℝ)*C*(S.card:ℝ)^2 + (Fintype.card B:ℝ)^2*(ε^2*W*S.card) := by
  simp_rw [Finset.mul_sum]
  have hi := Finset.sum_le_sum (s:=S) fun x _ =>
    Finset.sum_le_sum (s:=S) fun y _ => T.cover h x y
  apply hi.trans
  have hswap (x : ↥A) : (∑ y ∈ S, ∑ k, packetKernel D a g k x y) =
      ∑ k, ∑ y ∈ S, packetKernel D a g k x y := Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun k _ => T.kernel_bound he k S).trans_eq ?_
  rw [Finset.sum_add_distrib,Fintype.sum_prod_type]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  ring

omit [MeasurableSpace Ω] [Fintype B] [Fintype I] in
theorem packet_count (E : Finset ((↥A × J) × (↥A × J))) (S : Finset ↥A) :
    (∑ x ∈ S, ∑ y ∈ S, (edgeCount E (fun s => s.1.val) x.val y.val : ℝ)) =
      ((E.filter fun b => b.1.1 ∈ S ∧ b.2.1 ∈ S).card:ℝ) := by
  have hc (x y : ↥A) : (edgeCount E (fun s => s.1.val) x.val y.val : ℝ) =
      ∑ b ∈ E, if b.1.1 = x ∧ b.2.1 = y then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [edgeCount,bundle]
  have hswap (x : ↥A) : (∑ y ∈ S, ∑ b ∈ E,
      if b.1.1 = x ∧ b.2.1 = y then (1:ℝ) else 0) =
      ∑ b ∈ E, ∑ y ∈ S, if b.1.1 = x ∧ b.2.1 = y then (1:ℝ) else 0 := Finset.sum_comm
  simp_rw [hc,hswap]
  rw [Finset.sum_comm]
  have he (b : (↥A × J) × (↥A × J)) :
      (∑ x ∈ S, ∑ y ∈ S, if b.1.1 = x ∧ b.2.1 = y then (1:ℝ) else 0) =
      if b.1.1 ∈ S ∧ b.2.1 ∈ S then (1:ℝ) else 0 := by
    have h₁ (x : ↥A) : (∑ y ∈ S, if b.1.1 = x ∧ b.2.1 = y then (1:ℝ) else 0) =
        if b.1.1 = x then (if b.2.1 ∈ S then (1:ℝ) else 0) else 0 := by
      by_cases hx : b.1.1 = x <;> simp [hx]
    simp_rw [h₁]
    rw [Finset.sum_ite_eq]
    simp [ite_and]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp

end SarnakK.Frequency
