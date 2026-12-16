module

public import SarnakK.PlaneKLieInverse

/-!
# Explicit graded polynomials for inversion and multiplication
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open Malcev PrimeTransfer PrimeTransfer.MarkWave MvPolynomial
open scoped Classical BigOperators

variable {σ : Type} {r s M D a b n : ℕ}

variable (T : Series) (B : StructureConstants r s M)

def invPoly : Fin r → MvPolynomial (Fin r) ℚ :=
  toSecond T B (-toFirst T B X)

def mulPoly : Fin r → MvPolynomial (Fin r ⊕ Fin r) ℚ :=
  toSecond T B (bch T B (toFirst T B (X ∘ Sum.inl)) (toFirst T B (X ∘ Sum.inr)))

theorem invPoly_eval (x : Fin r → ℝ) :
    eval₂ (algebraMap ℚ ℝ) x ∘ invPoly T B = toSecond T B (-toFirst T B x) := by
  change aeval x ∘ invPoly T B = _
  have he : aeval x ∘ (X : Fin r → MvPolynomial (Fin r) ℚ) = x := by
    funext i; simp
  have hn : aeval x ∘ (-toFirst T B (X : Fin r → MvPolynomial (Fin r) ℚ)) =
      -toFirst T B x := by
    have h₀ := first_map T B (aeval x) (X : Fin r → MvPolynomial (Fin r) ℚ)
    rw [he] at h₀
    funext i
    simp only [Function.comp_apply,Pi.neg_apply,map_neg]
    exact congrArg Neg.neg (congrFun h₀ i)
  rw [invPoly,second_map,hn]

theorem mulPoly_eval (x y : Fin r → ℝ) :
    eval₂ (algebraMap ℚ ℝ) (Sum.elim x y) ∘ mulPoly T B =
      toSecond T B (bch T B (toFirst T B x) (toFirst T B y)) := by
  let f := aeval (R:=ℚ) (Sum.elim x y)
  have hx : f ∘ (X ∘ Sum.inl) = x := by funext i; simp [f]
  have hy : f ∘ (X ∘ Sum.inr) = y := by funext i; simp [f]
  change f ∘ mulPoly T B = _
  rw [mulPoly,second_map,bch_map,first_map,first_map,hx,hy]

def expense (r s : ℕ) (T : Series) :=
  r*(T.cost+2) + T.cost + 2 + s*(r*(T.cost+2)+2)

variable {T B}

theorem invPoly_bound (h : Controls B D B.wt) (ht : T.Admissible D) :
    Family B D (expense r s T) B.wt (invPoly T B) := by
  have hx : Family B D 0 B.wt X := by
    intro i
    rw [zero_mul]
    exact Fits.var _
  exact (second_bound h ht (first_bound h ht hx).neg).mono
    (one_le_two.trans h.two) (by unfold expense; omega)

theorem mulPoly_bound (h : Controls B D (Sum.elim B.wt B.wt)) (ht : T.Admissible D) :
    Family B D (expense r s T) (Sum.elim B.wt B.wt) (mulPoly T B) := by
  have hx : Family B D 0 (Sum.elim B.wt B.wt) (X ∘ Sum.inl) := by
    intro i
    rw [zero_mul]
    exact Fits.var (w:=Sum.elim B.wt B.wt) (Sum.inl i)
  have hy : Family B D 0 (Sum.elim B.wt B.wt) (X ∘ Sum.inr) := by
    intro i
    rw [zero_mul]
    exact Fits.var (w:=Sum.elim B.wt B.wt) (Sum.inr i)
  exact (second_bound h ht (bch_bound h (first_bound h ht hx) (first_bound h ht hy)
    ht)).mono (one_le_two.trans h.two) (by unfold expense; omega)

end SarnakK.Hecke.CoordinateInverse.Lie
