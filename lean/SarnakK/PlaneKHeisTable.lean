module

public import SarnakK.PlaneKHeisCoordinates
public import SarnakK.PlaneKHeisQuadratic

/-!
# A rational two-step table of height at most r+2
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Heisenberg
open Malcev PrimeTransfer MvPolynomial
open scoped Classical BigOperators

variable {r D : ℕ}

def correction {σ : Type} (e f : Fin (r+r+1) → σ) (i : Fin (r+r+1)) : MvPolynomial σ ℚ :=
  if i = centre r then mixed (e ∘ right) (f ∘ left) else 0

theorem correction_simple {σ : Type} {w : σ → ℕ} {e f : Fin (r+r+1) → σ}
    (he : ∀ i, w (e i) = weight i) (hf : ∀ i, w (f i) = weight i) (i : Fin (r+r+1)) :
    Simple w (weight i) r (correction e f i) := by
  unfold correction
  split
  next hi =>
    subst i
    rw [weight,ite_eq_left rfl]
    exact mixed_simple (fun j => (he _).trans (ite_eq_right (right_ne j)))
      (fun j => (hf _).trans (ite_eq_right (left_ne j)))
  exact Simple.zero

def prod (i : Fin (r+r+1)) : MvPolynomial (Fin (r+r+1) ⊕ Fin (r+r+1)) ℚ :=
  X (.inl i) + X (.inr i) + correction Sum.inl Sum.inr i

def inverse (i : Fin (r+r+1)) : MvPolynomial (Fin (r+r+1)) ℚ :=
  -X i + correction id id i

theorem prod_simple (i : Fin (r+r+1)) :
    Simple (Sum.elim weight weight) (weight i) (2+r) (prod i) := by
  let w : Fin (r+r+1) ⊕ Fin (r+r+1) → ℕ := Sum.elim weight weight
  have ha : Simple w (weight i) 1 (X (.inl i)) := Simple.var w (.inl i)
  have hb : Simple w (weight i) 1 (X (.inr i)) := Simple.var w (.inr i)
  exact (ha.add hb).add (correction_simple (e:=Sum.inl) (f:=Sum.inr)
    (fun _ => rfl) (fun _ => rfl) i)

theorem inverse_simple (i : Fin (r+r+1)) :
    Simple weight (weight i) (1+r) (inverse i) :=
  (Simple.var weight i).neg.add (correction_simple (e:=id) (f:=id) (fun _ => rfl)
    (fun _ => rfl) i)

theorem mixed_eval {σ : Type} (x : σ → ℝ) (a b : Fin r → σ) :
    eval₂ (algebraMap ℚ ℝ) x (mixed a b) = pair (x ∘ a) (x ∘ b) := by
  change aeval x (mixed a b) = _
  simp only [mixed,map_sum,map_mul,aeval_X,pair,Function.comp_apply]

theorem product_law (a b : H r) (i : Fin (r+r+1)) :
    coord r (a*b) i = eval₂ (algebraMap ℚ ℝ) (Sum.elim (coord r a) (coord r b)) (prod i) := by
  change atIndex (a*b) i = eval₂ _ (Sum.elim (atIndex a) (atIndex b)) _
  rw [prod,eval₂_add,eval₂_add,eval₂_X,eval₂_X]
  rcases index_cases i with ⟨j,rfl⟩|⟨j,rfl⟩|rfl
  · simp only [at_left,correction,left_ne,ite_false,eval₂_zero,add_zero,Sum.elim_inl,Sum.elim_inr]
    rfl
  · simp only [at_right,correction,right_ne,ite_false,eval₂_zero,add_zero,Sum.elim_inl,Sum.elim_inr]
    rfl
  simp only [at_centre,correction,ite_true,mixed_eval,Sum.elim_inl,Sum.elim_inr,pair,
    Function.comp_apply,at_left,at_right]
  rfl

theorem inverse_law (a : H r) (i : Fin (r+r+1)) :
    coord r (a⁻¹) i = eval₂ (algebraMap ℚ ℝ) (coord r a) (inverse i) := by
  change atIndex (a⁻¹) i = eval₂ _ (atIndex a) _
  rw [inverse,eval₂_add,eval₂_neg,eval₂_X]
  rcases index_cases i with ⟨j,rfl⟩|⟨j,rfl⟩|rfl
  · simp only [at_left,correction,left_ne,ite_false,eval₂_zero,add_zero]
    rfl
  · simp only [at_right,correction,right_ne,ite_false,eval₂_zero,add_zero]
    rfl
  simp only [at_centre,correction,ite_true,mixed_eval,pair,Function.comp_apply,id_eq,at_left,at_right]
  rfl

def law (r : ℕ) : GradedGroup (H r) (r+r+1) where
  coord := coord r
  weight := weight
  positive _ := by unfold weight; split <;> decide
  mulPoly := prod
  invPoly := inverse
  mulLaw := product_law
  invLaw := inverse_law
  mulDegree i := (prod_simple i).deg
  invDegree i := (inverse_simple i).deg

abbrev table (h : r+2 ≤ D) : Table (r+r+1) 2 D where
  G := H r
  law := law r
  zero := coord_one r
  sorted := sorted r
  closed := closed r
  positive := by decide
  bound i := show weight i ≤ 2 by unfold weight; split <;> decide
  product i := (prod_simple i).height (by omega) (by omega)
  inverse i := (inverse_simple i).height (by omega) (by omega)

end SarnakK.Hecke.CoordinateInverse.Heisenberg
