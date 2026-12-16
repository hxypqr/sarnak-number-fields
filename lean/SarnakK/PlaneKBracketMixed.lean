module

public import SarnakK.PlaneKBracketGraph

/-!
# Exact mixed bracket linearization on an interval
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

def rank (k : ℕ) := graphRank (4*(24+k))

def cost (k : ℕ) := graphCost (4*(24+k))

variable {A B C D : Finset ℤ} {Q : Finset Tuple} {f g h j : ℤ → Target d}

theorem linear_mixed (hn : 0 < N) (hm : 2*N ≤ M) (hm' : M ≤ 256*N)
    (ha : inWindow N A) (hb : inWindow N B) (hc : inWindow N C) (hd : inWindow N D)
    (hq : ∀ t ∈ Q, admissible A B C D t) (hs : N^3 ≤ 2^k*Q.card)
    (he : ∀ t ∈ Q, f t.1 + g t.2.1 = h t.2.2.1 + j t.2.2.2) :
    ∃ H ⊆ A, N ≤ 2^cost k * H.card ∧ ∃ r ≤ rank k,
      ∃ (l : Fin r → ℤ) (L : V r →ₗ[ℝ] V d) (b : V d),
        ∀ x ∈ H, f x = phases d (L (coordinates M l x) + b) := by
  have hM : 0 < M := by omega
  let _ : NeZero M := ⟨hM.ne'⟩
  have hmix := count_mixed hm ha hb hc hd hq he
  have ht : M^3 ≤ 2^(24+k)*mixed (lifted M A f) (lifted M B g) (lifted M C h) (lifted M D j) := by
    refine (Nat.pow_le_pow_left hm' 3).trans ?_
    rw [mul_pow,pow_add,Nat.mul_assoc,show 256^3 = (2:ℕ)^24 by decide]
    exact Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_left _ hmix))
  have he' := mixed_lower hM (lifted_size _ _ _) (lifted_size _ _ _) (lifted_size _ _ _) ht
  obtain ⟨H,hH,hh,hr⟩ := cyclic_patch hm ha he'
  exact ⟨H,hH,(show N ≤ M by omega).trans hh,hr⟩

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
