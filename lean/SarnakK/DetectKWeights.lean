module

public import SarnakK.DetectKComparison
public import SarnakK.MarkWaveRecoverLaws

/-!
# Splitting a weighted polynomial below the first interaction degree

For two vectors starting in grades r and t, every mixed term in
a polynomial of weighted degree less than r+t vanishes.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev MvPolynomial
open scoped Classical BigOperators

variable {I : Type} {w : I → ℕ} {p : MvPolynomial I ℚ} {r t : ℕ} {a : I →₀ ℕ}

def starts (w : I → ℕ) (r : ℕ) (x : I → ℝ) := ∀ i, w i < r → x i = 0

theorem single_weight {i : I} (hi : i ∈ a.support) : w i ≤ Finsupp.weight w a := by
  simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul]
  exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))).trans
    (Finset.single_le_sum (f := fun i => a i*w i) (fun _ _ => Nat.zero_le _) hi)

theorem pair_weight {i j : I} (hi : i ∈ a.support) (hj : j ∈ a.support) (hne : i ≠ j) :
    w i + w j ≤ Finsupp.weight w a := by
  simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ hi]
  refine Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp hi))) ?_
  exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))).trans
    (Finset.single_le_sum (f := fun i => a i*w i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hne.symm,hj⟩))

theorem agree_eval (hp : weightedTotalDegree w p < r) {x y : I → ℝ}
    (he : ∀ i, w i < r → x i = y i) :
    p.eval₂ (algebraMap ℚ ℝ) x = p.eval₂ (algebraMap ℚ ℝ) y := by
  rw [eval₂_eq,eval₂_eq]
  refine Finset.sum_congr rfl fun a ha => congrArg (_ * ·) ?_
  exact Finset.prod_congr rfl fun i hi =>
    congrArg (· ^ a i) (he i ((single_weight hi).trans_lt ((le_weightedTotalDegree w ha).trans_lt hp)))

theorem split_eval (hp : weightedTotalDegree w p < r+t) {x y : I → ℝ}
    (hx : starts w r x) (hy : starts w t y) (hd : ∀ i, x i ≠ 0 → y i = 0) :
    p.eval₂ (algebraMap ℚ ℝ) (x+y) + p.eval₂ (algebraMap ℚ ℝ) 0 =
      p.eval₂ (algebraMap ℚ ℝ) x + p.eval₂ (algebraMap ℚ ℝ) y := by
  simp only [eval₂_eq,Pi.zero_apply,← Finset.sum_add_distrib,← mul_add]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h : (∀ i ∈ a.support, x i = 0) ∨ (∀ j ∈ a.support, y j = 0) := by
    by_contra! h
    obtain ⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩ := h
    have hij : i ≠ j := by rintro rfl; exact hj' (hd _ hi')
    have hs : r + t ≤ w i + w j := Nat.add_le_add
      (le_of_not_gt fun hl => hi' (hx _ hl)) (le_of_not_gt fun hl => hj' (hy _ hl))
    exact (not_le_of_gt hp) ((hs.trans (pair_weight hi hj hij)).trans (le_weightedTotalDegree w ha))
  rcases h with h|h
  · have h₁ := Finset.prod_congr (s₁ := a.support) (s₂ := a.support) rfl
      (f := fun i => (x+y) i ^ a i) (g := fun i => y i ^ a i) (fun i hi => by simp [h i hi])
    have h₂ := Finset.prod_congr (s₁ := a.support) (s₂ := a.support) rfl
      (f := fun i => x i ^ a i) (g := fun i => (0:ℝ)^a i) (fun i hi => by rw [h i hi])
    rw [h₁,h₂,add_comm]
  have h₁ := Finset.prod_congr (s₁ := a.support) (s₂ := a.support) rfl
    (f := fun i => (x+y) i ^ a i) (g := fun i => x i ^ a i) (fun i hi => by simp [h i hi])
  have h₂ := Finset.prod_congr (s₁ := a.support) (s₂ := a.support) rfl
    (f := fun i => y i ^ a i) (g := fun i => (0:ℝ)^a i) (fun i hi => by rw [h i hi])
  rw [h₁,h₂]

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M : ℕ} {x y z u : X.G}

namespace CentralData

variable (A : X.CentralData s M)

include A in
theorem product_congr (hx : ∀ i, X.degree i < r → X.coord x i = X.coord z i)
    (hy : ∀ i, X.degree i < r → X.coord y i = X.coord u i)
    (i : X.I) (hi : X.degree i < r) : X.coord (x*y) i = X.coord (z*u) i := by
  obtain ⟨p,_,he⟩ := (A.law.formula i).2
  rw [he,he]
  apply agree_eval ((X.product_degree i he).trans_lt hi)
  rintro (j|j)
  · exact hx _
  exact hy _

include A in
theorem product_add (hx : starts X.degree r (X.coord x)) (hy : starts X.degree t (X.coord y))
    (i : X.I) (hi : X.degree i < r+t) : X.coord (x*y) i = X.coord x i + X.coord y i := by
  obtain ⟨p,_,he⟩ := (A.law.formula i).2
  let a := Sum.elim (X.coord x) (0 : X.I → ℝ)
  let b := Sum.elim (0 : X.I → ℝ) (X.coord y)
  have ha : starts (Sum.elim X.degree X.degree) r a := by
    rintro (j|j)
    · exact hx j
    exact fun _ => rfl
  have hb : starts (Sum.elim X.degree X.degree) t b := by
    rintro (j|j)
    · exact fun _ => rfl
    exact hy j
  have hd : ∀ i, a i ≠ 0 → b i = 0 := by
    rintro (j|j) hj
    · rfl
    exact (hj rfl).elim
  have hh := split_eval ((X.product_degree i he).trans_lt hi) ha hb hd
  have hab : a+b = Sum.elim (X.coord x) (X.coord y) := by funext j; cases j <;> simp [a,b]
  have hz : (0 : X.I ⊕ X.I → ℝ) = Sum.elim (X.coord 1) (X.coord 1) := by
    rw [A.law.zero]; funext j; cases j <;> rfl
  rw [hab,hz] at hh
  unfold a b at hh
  rw [← A.law.zero,← he,← he,← he,← he,mul_one,mul_one,one_mul,
    A.law.zero,Pi.zero_apply,add_zero] at hh
  exact hh

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
