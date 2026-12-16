module

public import SarnakK.RowSignPrune
public import SarnakK.RowSignPrices

/-!
# The horizontal alternative before simultaneous lifting
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open Overlap
variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {I P S : Finset (𝓞 K)} {G : Arcs I P} {t : ℝ}
    {k r : ℕ} {A : Stage e r} {T C M : ℝ} {L : Ladder A.law.scale T k}

theorem Prices.dichotomy (h : Prices A C L M) (g : Network G S t)
    (hp : 0 < (P.card:ℝ)) (m : ℕ) (hroom : 16*M*(m:ℝ) ≤ t*S.card) :
    HorizontalCase A S m M M ∨
      ∃ X ⊆ S, Network G X (t/4) ∧ ∀ x ∈ X, A.Eligible x (L.cost 51) (L.deg 51) := by
  rcases h.horizontal S m with hh | ⟨Y,hY,hc,hf⟩
  · exact Or.inl hh
  have hd : 16*((S \ Y).card:ℝ) ≤ t*S.card := (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 16)).trans
    (by rw [← mul_assoc]; exact hroom)
  obtain ⟨X,hX,hg⟩ := g.remove hp hY hd
  exact Or.inr ⟨X,hX.trans hY,hg,fun x hx => hf x (hX hx)⟩

end SarnakK.SimLift
