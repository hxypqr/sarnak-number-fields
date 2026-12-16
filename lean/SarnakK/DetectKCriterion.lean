module

public import SarnakK.DetectKTruncate

/-!
# The two polynomial path definitions coincide

The induction parameter is the difference between the coordinate grade
and the current number of derivatives. Each application uses one higher
difference through the same grade and the original path only in lower
grades. No nilmanifold interpolation theorem is needed for the converse.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Malcev.Terms
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M k n : ℕ} {g : 𝓞 K → X.G}
    (A : X.CentralData s M)

include A in
theorem drop_product {u v : 𝓞 K → X.G}
    (hu : X.fall k u) (hv : v ∈ X.paths) (i : X.I) :
    DegreeDrop e (X.degree i) k (fun t => X.coord (u t*v t) i - X.coord (v t) i) := by
  let x (t) := Sum.elim (X.coord (u t)) (X.coord (v t))
  let y (t) := Sum.elim (X.coord 1) (X.coord (v t))
  let w := Sum.elim X.degree X.degree
  have hx : ∀ j, (monomials e (w j)).Spans (fun t => x t j) := by
    rintro (j|j)
    · exact (X.graded _).mp hu.path j
    exact (X.graded _).mp hv j
  have hy : ∀ j, (monomials e (w j)).Spans (fun t => y t j) := by
    rintro (j|j)
    · exact monomial_constant e _ _
    exact (X.graded _).mp hv j
  have hd : ∀ j, DegreeDrop e (w j) k (fun t => x t j - y t j) := by
    rintro (j|j)
    · simp only [x,y,Sum.elim_inl,A.law.zero,Pi.zero_apply,sub_zero]
      exact hu j
    simp only [x,y,Sum.elim_inr,sub_self]
    exact DegreeDrop.zero _ _ _
  obtain ⟨p,_,he⟩ := (A.law.formula i).2
  have hh := DegreeDrop.eval_delta (x := x) (y := y) (w := w) hx hy hd (X.product_degree i he)
  simpa only [x,y,← he,one_mul] using hh

variable {A}

theorem FromLayer.recover (n : ℕ) (h : A.FromLayer k g) (i : X.I) (hi : X.degree i ≤ k+n) :
    DegreeDrop e (X.degree i) k (fun t => X.coord (g t) i) := by
  induction n generalizing k g i with
  | zero =>
    rcases lt_or_eq_of_le hi with hl|he
    · have hz (t : 𝓞 K) := A.mem_layer.mp (h.value t) i hl
      simp only [hz]
      exact DegreeDrop.zero _ _ _
    exact h.equal i he
  | succ n ih =>
    by_cases hd : X.degree i ≤ k+n
    · exact ih h i hd
    have hdeg : X.degree i - k = n+1 := by omega
    refine ⟨?_,fun hl => by omega⟩
    rw [hdeg]
    apply recover_spans
    intro j
    let a := OrdinaryLaw.timeBasis e j
    have hu := fall_cut (r := X.degree i+1) (g := X.diff a g) (k := k+1)
      (fun l hl => ih (h.diff a) l (by omega))
    have hv := fall_cut (r := X.degree i) (g := g) (k := k)
      (fun l hl => ih h l (by omega))
    have hh := (A.drop_product hu hv.path i).span.raise (show X.degree i - (k+1) ≤ n by omega)
    simpa only [A.subtract_right,PolynomialSpace.diff,inv_mul_cancel_right] using hh

theorem group_polynomial_iff (A : X.CentralData s M) (g : 𝓞 K → X.G) :
    A.GroupPolynomial g ↔ g ∈ X.paths := by
  refine ⟨fun h => ?_,A.polynomial⟩
  have hh : A.FromLayer 0 g := by
    intro l t
    rw [zero_add]
    exact h l t
  exact fall.path (k := 0) fun i => hh.recover (X.degree i) i (by omega)

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
