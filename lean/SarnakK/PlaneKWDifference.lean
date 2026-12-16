module

public import SarnakK.PlaneKWeyl
public import SarnakK.RowSignUnit
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The leading coefficients of a coordinate difference
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph.Weyl
open NumberField OrdinaryLaw Filter Horizontal SimLift MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "dK" => Module.finrank ℚ K

variable {ι : Type} {s : ℕ}

def shift (i : ι) (h : ℝ) (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  rescale (Pi.single i h) 1 P

theorem shift_eval (i : ι) (h : ℝ) (P : MvPolynomial ι ℝ) (x : ι → ℝ) :
    eval x (shift i h P) = eval (Pi.single i h + x) P := by
  rw [shift,rescale_eval,one_smul]

theorem shift_top (i : ι) (h : ℝ) (P : MvPolynomial ι ℝ) (m : ι →₀ ℕ)
    (hd : P.totalDegree ≤ m.degree) : (shift i h P).coeff m = P.coeff m := by
  rw [shift,rescale_top_coeff P hd _ _ m rfl,one_pow,one_mul]

theorem drop_degree {P : MvPolynomial ι ℝ} (hp : P.totalDegree ≤ s+1)
    (ht : ∀ m : ι →₀ ℕ, m.degree = s+1 → P.coeff m = 0) : P.totalDegree ≤ s := by
  apply Finset.sup_le
  intro m hm
  have h : m.degree ≤ s+1 := (le_totalDegree hm).trans hp
  exact Nat.le_of_lt_succ (lt_of_le_of_ne h (fun he => (mem_support_iff.mp hm) (ht m he)))

theorem subtract_shift_degree {P : MvPolynomial ι ℝ} (hp : P.totalDegree ≤ s+1)
    (i : ι) (a b : ℝ) : (shift i a P - shift i b P).totalDegree ≤ s := by
  refine drop_degree ((totalDegree_sub ..).trans (max_le
    ((rescale_degree ..).trans hp) ((rescale_degree ..).trans hp))) ?_
  intro m hm
  rw [coeff_sub,shift_top _ _ P m (hp.trans hm.ge),shift_top _ _ P m (hp.trans hm.ge),sub_self]

theorem lower_degree [Fintype ι] {P : MvPolynomial ι ℝ} (hp : P.totalDegree ≤ s+1) :
    (P - assemble (block (s+1) P)).totalDegree ≤ s := by
  classical
  refine drop_degree ((totalDegree_sub ..).trans
    (max_le hp (assemble_homogeneous _).totalDegree_le)) ?_
  intro m hm
  rw [coeff_sub,sub_eq_zero]
  exact (congrFun (block_assemble (block (s+1) P)) ⟨m,hm⟩).symm

theorem degree_erase {m : ι →₀ ℕ} {i : ι} (hi : i ∈ m.support) :
    (m-Finsupp.single i 1).degree+1 = m.degree := by
  have he : Finsupp.single i 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  simpa using congrArg Finsupp.degree (tsub_add_cancel_of_le he)

theorem shift_next_monomial (i : ι) (h : ℝ) (u : ι →₀ ℕ) (c : ℝ) :
    let P := monomial u c
    ∀ m : ι →₀ ℕ, P.totalDegree ≤ m.degree+1 →
      (shift i h P).coeff m = P.coeff m + h*(pderiv i P).coeff m := by
  refine induction_on_monomial (motive := fun P : MvPolynomial ι ℝ =>
    ∀ m : ι →₀ ℕ, P.totalDegree ≤ m.degree+1 →
      (shift i h P).coeff m = P.coeff m + h*(pderiv i P).coeff m) ?_ ?_ u c
  · intro b m _
    simp [shift,rescale]
  intro P j ih m hm
  by_cases hp : P = 0
  · simp [hp,shift]
  rw [totalDegree_mul_of_isDomain hp (X_ne_zero _),totalDegree_X] at hm
  have h₀ := Nat.le_of_succ_le_succ hm
  have hs : shift i h (P*X j) = C ((Pi.single i h : ι → ℝ) j)*shift i h P + shift i h P * X j := by
    rw [shift,map_mul]
    have he : rescale (Pi.single i h) 1 (X j) = C ((Pi.single i h : ι → ℝ) j) + C 1 * X j :=
      bind₁_X_right _ _
    rw [he,map_one,one_mul,mul_add,mul_comm _ (C _)]
    rfl
  have hx : P*pderiv i (X j) = C ((Pi.single i 1 : ι → ℝ) j) * P := by
    by_cases hj : j = i <;> simp [hj]
  rw [hs,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C_mul,shift_top i h P m h₀,pderiv_mul,hx,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C_mul,
    coeff_mul_X',coeff_mul_X',coeff_mul_X']
  split
  · next hj =>
      rw [ih _ (by rw [degree_erase hj]; exact h₀)]
      by_cases hji : j = i <;> simp [hji]
      ring
  · by_cases hji : j = i <;> simp [hji]

theorem shift_next (i : ι) (h : ℝ) (P : MvPolynomial ι ℝ) (m : ι →₀ ℕ)
    (hd : P.totalDegree ≤ m.degree+1) :
    (shift i h P).coeff m = P.coeff m + h*(pderiv i P).coeff m := by
  unfold shift
  rw [P.as_sum,map_sum,map_sum,coeff_sum,coeff_sum,coeff_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  exact shift_next_monomial i h u _ m
    ((totalDegree_monomial_le ..).trans ((le_totalDegree hu).trans hd))

theorem subtract_shift_top {P : MvPolynomial ι ℝ} (hp : P.totalDegree ≤ s+1)
    (i : ι) (a b : ℝ) (m : ι →₀ ℕ) (hm : m.degree = s) :
    (shift i a P - shift i b P).coeff m =
      (a-b)*P.coeff (m+Finsupp.single i 1)*(m i+1:ℝ) := by
  subst s
  rw [coeff_sub,shift_next _ _ P m hp,shift_next _ _ P m hp,coeff_pderiv]
  ring

end SarnakK.PrimeTransfer.MarkGraph.Weyl
