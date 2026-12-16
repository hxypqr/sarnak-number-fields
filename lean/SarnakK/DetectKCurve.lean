module

public import SarnakK.DetectKBracket

/-!
# Real polynomial curves and the group operations
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Lifting PowerPath Polynomial
open scoped Classical BigOperators commutatorElement

theorem specialize_degree {I : Type} {w : I → ℕ} {p : MvPolynomial I ℚ}
    {d : ℕ} (hp : p.weightedTotalDegree w ≤ d) {g : I → Polynomial ℝ}
    (hg : ∀ i, (g i).natDegree ≤ w i) :
    (specialize (algebraMap ℚ ℝ) p g).natDegree ≤ d := by
  unfold specialize
  apply natDegree_sum_le_of_forall_le
  intro a ha
  have hw := (MvPolynomial.le_weightedTotalDegree w ha).trans hp
  simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul] at hw
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  exact (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hg i))).trans hw)

def RealDegree (d : ℕ) (f : ℝ → ℝ) :=
  ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ ∀ t, f t = P.eval t

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M : ℕ}

def Curve (X : PolynomialSpace e) (f : ℝ → X.G) :=
  ∀ i, RealDegree (X.degree i) fun t => X.coord (f t) i

namespace CentralData

variable (A : X.CentralData s M) {f g : ℝ → X.G}

theorem ray_curve (i : X.I) : X.Curve (A.ray i) :=
  fun j => ⟨_,A.power_degree _ j,fun t => A.flow_coord _ t _⟩

theorem const_curve (x : X.G) : X.Curve (fun _ => x) :=
  fun i => ⟨C (X.coord x i),by simp,fun _ => eval_C.symm⟩

include A in
theorem curve_product (hf : X.Curve f) (hg : X.Curve g) :
    X.Curve (fun t => f t * g t) := by
  unfold Curve RealDegree at hf hg
  choose P hp hp' using hf
  choose Q hq hq' using hg
  intro i
  obtain ⟨p,_,he⟩ := (A.law.formula i).2
  have hd (j : X.I ⊕ X.I) :
      (Sum.elim P Q j).natDegree ≤ Sum.elim X.degree X.degree j := by
    cases j with
    | inl j => exact hp j
    | inr j => exact hq j
  refine ⟨_,specialize_degree (X.product_degree i he) hd,?_⟩
  intro t
  dsimp only
  rw [he,eval_specialize]
  congr 1
  funext j
  cases j with
  | inl j => exact hp' j t
  | inr j => exact hq' j t

include A in
theorem curve_inverse (hf : X.Curve f) : X.Curve (fun t => (f t)⁻¹) := by
  unfold Curve RealDegree at hf
  choose P hp hp' using hf
  intro i
  obtain ⟨p,_,he⟩ := (A.law.formula i).1
  refine ⟨_,specialize_degree (X.inverse_degree i he) hp,?_⟩
  intro t
  dsimp only
  rw [he,eval_specialize,show X.coord (f t) = _ from funext (fun j => hp' j t)]

include A in
theorem curve_commutator (hf : X.Curve f) (hg : X.Curve g) :
    X.Curve (fun t => ⁅f t,g t⁆) := by
  simp only [commutatorElement_def]
  exact A.curve_product (A.curve_product (A.curve_product hf hg) (A.curve_inverse hf))
    (A.curve_inverse hg)

include A in
theorem curve_degree (hf : X.Curve f) (i : X.I) :
    RealDegree s (fun t => X.coord (f t) i) := by
  obtain ⟨P,hp,he⟩ := hf i
  exact ⟨P,hp.trans (A.bound _),he⟩

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
