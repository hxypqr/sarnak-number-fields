module

public import SarnakK.RealizeKPairCharacter
public import SarnakK.MarkWaveFilteredFormula

/-!
# Polynomiality of logarithms at the original filtration degree

Weighted substitution prevents a loss of degree when multiplying
the same input repeatedly. Interpolating the first power coefficient
then gives an ordinary polynomial of degree at most s.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev MvPolynomial NumberField Lifting.Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {p : Presentation}
    {M : Realization p} {s D : ℕ} {j : Fin p.dim}

def powerPoly (M : Realization p) : ℕ → Fin p.dim → MvPolynomial (Fin p.dim) ℚ
  | 0 => fun _ => 0
  | n+1 => fun i => bind₁ (Sum.elim (powerPoly M n) X) (M.law.mulPoly i)

theorem power_degree (e : Coordinates K) (M : Realization p) (n : ℕ) (i : Fin p.dim) :
    weightedTotalDegree M.law.weight (powerPoly M n i) ≤ M.law.weight i := by
  induction n generalizing i with
  | zero => simp [powerPoly,weightedTotalDegree_zero]
  | succ n ih =>
    rw [powerPoly]
    apply weighted_subst e (M.law.mulDegree i)
    rintro (k|k)
    · exact ih k
    simp [weightedTotalDegree,support_X,Finsupp.weight_single]

theorem power_eval (h : NilSize M s D) (x : M.G) (n : ℕ) (i : Fin p.dim) :
    (powerPoly M n i).eval₂ (algebraMap ℚ ℝ) (M.law.coord x) = M.law.coord (x^n) i := by
  induction n generalizing i with
  | zero => simp [powerPoly,h.identity]
  | succ n ih =>
    rw [powerPoly,eval_subst,pow_succ,M.law.mulLaw]
    congr 1
    funext k
    rcases k with k|k
    · exact ih k
    simp

theorem log_formula (h : NilSize M s D) (x : M.G) (i : Fin p.dim) :
    logarithm h x i = blend s 1 (fun n => M.law.coord (x^n) i) := by
  let u := PowerFlow.ofPoint h x
  exact (blend_coeff ((u.degree i).trans (h.weight i))
    (fun n => by rw [← u.coord,u.nat]) 1).symm

theorem log_polynomial (e : Coordinates K) (h : NilSize M s D) (i : Fin p.dim) :
    ∃ P : MvPolynomial (Fin p.dim) ℝ, P.totalDegree ≤ s ∧
      ∀ x, logarithm h x i = eval (M.law.coord x) P := by
  let Q (n : ℕ) := MvPolynomial.map (algebraMap ℚ ℝ) (powerPoly M (n+1) i)
  refine ⟨∑ n ∈ Finset.range (s+1), Q n * C (Lifting.Interpolation.gridWeight s 1 n:ℝ),?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro n _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,add_zero]
    exact Finset.sup_le fun _ hm => (le_totalDegree (support_map_subset _ _ hm)).trans
      ((ordinary_le_weighted M.law.positive _).trans ((power_degree e M _ i).trans (h.weight i)))
  intro x
  simp only [log_formula h,blend,map_sum,map_mul,eval_C,Q,eval_map,power_eval h]

theorem initial_polynomial (e : Coordinates K) (h : NilSize M s D)
    (z : Set.Iic j → ℤ) (q : ℕ) :
    ∃ P : MvPolynomial (Fin p.dim) ℝ, P.totalDegree ≤ s ∧
      ∀ x, (q:ℝ) * initialForm h z x = eval (M.law.coord x) P := by
  choose Q hQ he using log_polynomial e h
  refine ⟨∑ i, C ((q:ℝ) * z i) * Q i.val,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact hQ _
  intro x
  simp only [initialForm,he,Finset.mul_sum,map_sum,map_mul,eval_C,mul_assoc]

end SarnakK.PrimeTransfer.MarkWave.NilPair
