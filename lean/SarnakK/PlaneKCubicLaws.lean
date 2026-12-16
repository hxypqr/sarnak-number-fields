module

public import SarnakK.PlaneKCubicMonomials

/-!
# Explicit multiplication and inversion polynomials of the cubic jet group
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Cubic
open Malcev PrimeTransfer Heisenberg
open scoped Classical BigOperators

variable {r D : ℕ}

open MvPolynomial
variable {σ : Type} {w : σ → ℕ}
  {e f : Ind r → σ}

def prod (e f : Ind r → σ) : Ind r → MvPolynomial σ ℚ
  | .inl i => X (e (xx i)) + X (f (xx i))
  | .inr (.inl (i,j)) => X (e (aa i j)) + X (f (aa i j))
  | .inr (.inr (.inl i)) => X (e (yy i)) + X (f (yy i)) + gradPoly e f i
  | .inr (.inr (.inr _)) =>
    X (e (zz r)) + X (f (zz r)) + pairPoly e f + quadPoly e f

def inv (e : Ind r → σ) : Ind r → MvPolynomial σ ℚ
  | .inl i => -X (e (xx i))
  | .inr (.inl (i,j)) => -X (e (aa i j))
  | .inr (.inr (.inl i)) => -X (e (yy i)) + gradPoly e e i
  | .inr (.inr (.inr _)) => -X (e (zz r)) + pairPoly e e + -quadPoly e e

theorem var_simple (he : ∀ i, w (e i) = wt i) (i : Ind r) :
    Simple w (wt i) 1 (X (e i)) := by rw [← he]; exact Simple.var _ _

theorem prod_simple (he : ∀ i, w (e i) = wt i) (hf : ∀ i, w (f i) = wt i) (i : Ind r) :
    Simple w (wt i) (dim r+2) (prod e f i) := by
  have hv (j) := (var_simple he j).add (var_simple hf j)
  rcases i with i|⟨i,j⟩|i|⟨⟩
  · exact raise (hv (xx i)) (by omega)
  · exact raise (hv (aa i j)) (by omega)
  · exact raise ((hv (yy i)).add (grad_simple he hf i)) (by unfold dim; nlinarith)
  exact raise (((hv (zz r)).add (pair_simple he hf)).add (quad_simple he hf))
    (by unfold dim; nlinarith)

theorem inv_simple (he : ∀ i, w (e i) = wt i) (i : Ind r) :
    Simple w (wt i) (dim r+2) (inv e i) := by
  have hv (j) := (var_simple he j).neg
  rcases i with i|⟨i,j⟩|i|⟨⟩
  · exact raise (hv (xx i)) (by omega)
  · exact raise (hv (aa i j)) (by omega)
  · exact raise ((hv (yy i)).add (grad_simple he he i)) (by unfold dim; nlinarith)
  exact raise (((hv (zz r)).add (pair_simple he he)).add (quad_simple he he).neg)
    (by unfold dim; nlinarith)

variable {x : σ → ℝ} {b c : H r}

theorem prod_eval (he : ∀ i, x (e i) = read b i) (hf : ∀ i, x (f i) = read c i)
    (i : Ind r) : eval₂ (algebraMap ℚ ℝ) x (prod e f i) = read (b*c) i := by
  change aeval x _ = _
  rcases i with i|⟨i,j⟩|i|⟨⟩ <;>
    simp only [prod,gradPoly,pairPoly,quadPoly,map_add,map_sum,map_mul,aeval_X,he,hf,
      xx,aa,yy,zz,read,← mul_assoc] <;> rfl

theorem inv_eval (he : ∀ i, x (e i) = read b i)
    (i : Ind r) : eval₂ (algebraMap ℚ ℝ) x (inv e i) = read b⁻¹ i := by
  change aeval x _ = _
  rcases i with i|⟨i,j⟩|i|⟨⟩ <;>
    simp only [inv,gradPoly,pairPoly,quadPoly,map_neg,map_add,map_sum,map_mul,aeval_X,he,
      xx,aa,yy,zz,read,← mul_assoc] <;> rfl

end SarnakK.Hecke.CoordinateInverse.Cubic
