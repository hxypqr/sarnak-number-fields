module

public import SarnakK.DetectKLogTrace

/-! # Polynomial first-velocity calculus in the original coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators


open Polynomial PowerPath Interpolation
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M : ℕ} {A : X.CentralData s M}
    {f g : ℕ → X.G} {u v : X.I → ℝ}


def Track (X : PolynomialSpace e) (f : ℕ → X.G) (u : X.I → ℝ) :=
  f 0 = 1 ∧ ∀ i, ∃ p : Polynomial ℝ,
    p.coeff 1 = u i ∧ ∀ n : ℕ, X.coord (f n) i = p.eval (n:ℝ)

theorem track_const (A : X.CentralData s M) : Track X (fun _ => 1) 0 :=
  ⟨rfl,fun i => ⟨0,by simp,fun n => by simp [A.law.zero]⟩⟩

theorem track_powers (A : X.CentralData s M) (x : X.G) :
    Track X (fun n => x^n) (A.logarithm x) := by
  refine ⟨pow_zero x,fun i => ⟨A.powerPoly x i,?_,?_⟩⟩
  · rw [A.log_eq,A.log_flow]
  intro n
  rw [← A.flow_coord,A.flow_nat]

def jetPair {I : Type} [Fintype I] (p : MvPolynomial (I ⊕ I) ℚ) (u v : I → ℝ) :=
  (∑ j, algebraMap ℚ ℝ (p.coeff (Finsupp.single (Sum.inl j) 1)) * u j) +
  (∑ j, algebraMap ℚ ℝ (p.coeff (Finsupp.single (Sum.inr j) 1)) * v j)

theorem track_product (A : X.CentralData s M) (hf : Track X f u) (hg : Track X g v)
    (i : X.I) (p : MvPolynomial (X.I ⊕ X.I) ℚ)
    (he : ∀ a b, X.coord (a*b) i = p.eval₂ (algebraMap ℚ ℝ) (Sum.elim (X.coord a) (X.coord b))) :
    ∃ P : Polynomial ℝ, P.coeff 1 = jetPair p u v ∧
      ∀ n : ℕ, X.coord ((f*g) n) i = P.eval (n:ℝ) := by
  choose P hp hp' using hf.2
  choose Q hq hq' using hg.2
  refine ⟨specialize (algebraMap ℚ ℝ) p (Sum.elim P Q),?_,?_⟩
  · rw [first_coeff,Fintype.sum_sum_type]
    · simp only [Sum.elim_inl,Sum.elim_inr,hp,hq,jetPair]
    intro j
    cases j with
    | inl j =>
      simpa only [hf.1,A.law.zero,Pi.zero_apply,Nat.cast_zero,Sum.elim_inl] using (hp' j 0).symm
    | inr j =>
      simpa only [hg.1,A.law.zero,Pi.zero_apply,Nat.cast_zero,Sum.elim_inr] using (hq' j 0).symm
  intro n
  rw [Pi.mul_apply,he,eval_specialize]
  congr 1
  funext j
  cases j <;> simp only [Sum.elim_inl,Sum.elim_inr,hp',hq']

theorem track_mul (A : X.CentralData s M) (hf : Track X f u) (hg : Track X g v) :
    Track X (f*g) (u+v) := by
  refine ⟨by simp [hf.1,hg.1],?_⟩
  intro i
  obtain ⟨p,_,he⟩ := (A.law.formula i).2
  obtain ⟨P,hp,hp'⟩ := track_product A hf (track_const A) i p he
  obtain ⟨Q,hq,hq'⟩ := track_product A (track_const A) hg i p he
  obtain ⟨R,hr,hr'⟩ := track_product A hf hg i p he
  obtain ⟨S,hs,hs'⟩ := hf.2 i
  obtain ⟨T,ht,ht'⟩ := hg.2 i
  have h₁ : P = S := on_naturals (fun n => by simpa only [Pi.mul_apply,mul_one,hs'] using (hp' n).symm)
  have h₂ : Q = T := on_naturals (fun n => by simpa only [Pi.mul_apply,one_mul,ht'] using (hq' n).symm)
  rw [h₁,hs] at hp
  rw [h₂,ht] at hq
  refine ⟨R,?_,hr'⟩
  rw [hr,Pi.add_apply,hp,hq]
  simp [jetPair]

end SarnakK.PrimeTransfer.MarkWave.OneParameter
