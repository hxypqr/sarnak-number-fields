module

public import SarnakK.CharBridgePlaneHeight

/-! # Rational rows of the inverse adapted basis -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Plane
open Module

variable {I J : Type} [Fintype I] [Fintype J]
variable {w : I → ℕ} {v : J → ℕ} {m l : ℕ} {A : Matrix I J ℚ}

def raw (A : Matrix I J ℚ) (i : I) : I ⊕ J → ℚ
  | .inl k => if i = k then 1 else 0
  | .inr r => A i r

omit [Fintype I] [Fintype J] in
theorem raw_cast (i : I) (a : I ⊕ J) :
    (raw A i a : ℝ) = column A a i := by
  cases a with
  | inl k => by_cases h : i = k <;> simp [raw,column,h]
  | inr k => rfl

omit [Fintype I] [Fintype J] in
theorem raw_size {b : ℕ} (hn : ∀ i j, (A i j).num.natAbs ≤ b)
    (hd : ∀ i j, (A i j).den ≤ b) (i : I) (a : I ⊕ J) :
    (raw A i a).num.natAbs ≤ b+1 ∧ (raw A i a).den ≤ b+1 := by
  cases a with
  | inl k => by_cases h : i = k <;> simp [raw,h]
  | inr k => exact ⟨(hn i k).trans (Nat.le_succ _),(hd i k).trans (Nat.le_succ _)⟩

namespace Slice
variable (L : Slice w v A m l)

theorem inverse {b : ℕ} (hi : Fintype.card I ≤ b) (hn : ∀ i j, (A i j).num.natAbs ≤ b)
    (hd : ∀ i j, (A i j).den ≤ b) :
    ∃ M : Matrix L.indices I ℚ,
      (∀ a i, (M a i).num.natAbs ≤ height b) ∧
      (∀ a i, (M a i).den ≤ height b) ∧
      ∀ x a, L.read x a = ∑ i, (M (L.mark a) i:ℝ)*x i := by
  let B : Matrix I L.indices ℚ := Matrix.of fun i a => raw A i a.val
  have he (x : L.indices → ℝ) (i : I) :
      L.basis.equivFun.symm x i = ∑ a, (B i a:ℝ)*x a := by
    rw [Basis.equivFun_symm_apply,Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    change x a * L.basis a i = (raw A i a.val:ℝ)*x a
    rw [raw_cast,L.value,mul_comm]
  obtain ⟨M,h₁,h₂,h⟩ := matrix_inverse B L.basis.equivFun.symm
    (hi.trans (Nat.le_succ b)) (fun i a => (raw_size hn hd i a.val).1)
    (fun i a => (raw_size hn hd i a.val).2) he
  exact ⟨M,h₁,h₂,fun x a => h x (L.mark a)⟩

end Slice

end Plane
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport