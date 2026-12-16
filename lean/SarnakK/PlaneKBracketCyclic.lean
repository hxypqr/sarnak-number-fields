module

public import SarnakK.PlaneKBracketReal

/-!
# A cyclic inverse theorem for exact vector-valued real relations
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

variable [NeZero M] {A : Finset (ZMod M)} {f : ZMod M → V d}

theorem cyclic_real_freiman (he : M^3 ≤ 2^k * (graph f A).addEnergy (graph f A)) :
    ∃ H ⊆ A, M ≤ 2^graphCost k * H.card ∧
      (∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, ∀ e ∈ H, a+e = b+c → f a+f e = f b+f c) ∧ ∃ r ≤ graphRank k,
      ∃ (l : Fin r → ℤ) (L : V r →ₗ[ℝ] V d) (b : V d),
        ∀ x ∈ H, f x = L (coordinates M l x.valMinAbs) + b := by
  have hM := NeZero.pos M
  have hs := (Finset.card_le_univ A).trans_eq (ZMod.card M)
  obtain ⟨B,hB,hb,hf⟩ := freiman f (real_separates d) (by decide : 0 < 6) hM hs he
  have h₀ : 1 ≤ cleanBits 6 k := by unfold cleanBits; omega
  have hd : (Fintype.card (ZMod M):ℝ) ≤ 2^cleanBits 6 k * B.card := by
    rw [ZMod.card]
    exact_mod_cast hb
  obtain ⟨S,hS,hq⟩ := quasi_bogolyubov_fixed h₀ hd
  obtain ⟨r,hr,⟨C⟩⟩ := Lattice.cyclic_chart S
  have hr' : r ≤ graphRank k := hr.trans (Nat.succ_le_succ hS)
  have hn := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hM.trans_le hb))
  obtain ⟨H,hH,hh,l,L,b,h⟩ := real_patch C hf hq hn
  refine ⟨H,hH.trans hB,?_,?_,r,hr',l,L,b,h⟩
  case refine_2 =>
    intro x hx y hy z hz w hw h
    have hxy : x-y = z-w := by
      rw [sub_eq_sub_iff_add_eq_add]
      exact h.trans (add_comm _ _)
    have hu := hf.sub (hH hx) (hH hy)
    rw [hxy,hf.sub (hH hz) (hH hw),sub_eq_sub_iff_add_eq_add] at hu
    exact hu.symm.trans (add_comm _ _)
  rw [graphCost,pow_add,Nat.mul_assoc]
  exact hb.trans (Nat.mul_le_mul_left _
    (hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (cellCost_mono hr')))))

theorem cyclic_real (he : M^3 ≤ 2^k * (graph f A).addEnergy (graph f A)) :
    ∃ H ⊆ A, M ≤ 2^graphCost k * H.card ∧ ∃ r ≤ graphRank k,
      ∃ (l : Fin r → ℤ) (L : V r →ₗ[ℝ] V d) (b : V d),
        ∀ x ∈ H, f x = L (coordinates M l x.valMinAbs) + b := by
  obtain ⟨H,hH,hh,_,h⟩ := cyclic_real_freiman he
  exact ⟨H,hH,hh,h⟩

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
