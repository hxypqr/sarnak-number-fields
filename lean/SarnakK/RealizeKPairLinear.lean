module

public import SarnakK.RealizeKPairRows

/-!
# One denominator and one height for both projected vertex maps
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev GraphLie SimLift
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p} {s D A q r a b : ℕ}
    {h : NilSize M s D} {L : SkewLaw r} {π : M.G → (Fin r → ℝ) × ℝ}

theorem SkewQuotient.linear (Q : SkewQuotient h r A) :
    LinearQuotient h Q.law 1 A Q.π := by
  refine ⟨Nat.one_pos,fun i => ⟨Q.horizontal i,Q.hbound i,?_⟩,
    ⟨Q.central,Q.cbound,?_⟩,Q.map_mul,Q.onto⟩
  · intro x; simp only [Nat.cast_one,one_mul,Q.first]
  intro x; simp only [Nat.cast_one,one_mul,Q.second]

theorem RowAt.mono {f : M.G → ℝ} {B : ℕ} (ht : RowAt h q A f) (hab : A ≤ B) :
    RowAt h q B f := by
  obtain ⟨z,hz,he⟩ := ht
  exact ⟨z,fun i => (hz i).trans hab,he⟩

theorem LinearQuotient.pair (Q : LinearQuotient h L 1 (D^a) π)
    {φ : M.G ≃* M.G} {c : GraphCode (Fin p.dim) (D^b)}
    (hi : Implements h φ (decode c)) (hd : 1 ≤ D) (hm : p.dim ≤ D) :
    LinearQuotient h L (codeDen c) (D^(1+(a+b))) π ∧
      LinearQuotient h L (codeDen c) (D^(1+(a+b))) (π ∘ φ) := by
  have hc : codeDen c * D^a ≤ D^(1+(a+b)) := by
    rw [mul_comm,pow_add D 1,pow_one,pow_add]
    exact (Nat.mul_le_mul_left _ (codeDen_le c (Nat.one_le_pow _ _ hd))).trans
      (Nat.le_mul_of_pos_left _ hd)
  have hr : p.dim * (D^a * D^b) ≤ D^(1+(a+b)) := by
    rw [pow_add D 1,pow_one,pow_add]
    exact Nat.mul_le_mul_right _ hm
  refine ⟨⟨codeDen_pos _,fun i => (Q.first i).scale hc,Q.second.scale hc,Q.map_mul,Q.onto⟩,
    codeDen_pos _,fun i => ((Q.first i).precompose hi).mono hr,
    (Q.second.precompose hi).mono hr,?_,Q.onto.comp φ.surjective⟩
  intro x y
  simp only [Function.comp_apply,φ.map_mul,Q.map_mul]

theorem LinearQuotient.map_one (Q : LinearQuotient h L q A π) : π 1 = 0 := by
  have he := Q.map_mul 1 1
  rw [one_mul] at he
  have hu := TwoStep.cancel_left L.B L.alt (π 1) (π 1)
  rw [← he] at hu
  exact hu.symm.trans (by simp [TwoStep.mul,TwoStep.inverse,L.alt])

theorem LinearQuotient.map_inv (Q : LinearQuotient h L q A π) (x : M.G) :
    π (x⁻¹) = TwoStep.inverse (π x) := by
  have he := TwoStep.cancel_left L.B L.alt (π x) (π (x⁻¹))
  rw [← Q.map_mul,mul_inv_cancel,Q.map_one] at he
  simpa [TwoStep.mul] using he.symm

end SarnakK.PrimeTransfer.MarkWave.NilPair
