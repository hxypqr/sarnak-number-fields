module

public import SarnakK.RaisingBridgePowerHeight
public import SarnakK.RaisingBridgeNormalLine

/-!
# Integer polynomial horizontal forms in the group coordinates

A rational form is considered after clearing its coefficients.
The polynomial may be nonlinear in the chart coordinates. Its
character on the group is required to be additive.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Malcev PowerPath Horizontal MvPolynomial
open scoped Classical

variable {p : Presentation} {M : Realization p} {s D : ℕ}

structure HorizontalForm (M : Realization p) (s D : ℕ) where
  P : MvPolynomial (Fin p.dim) ℤ
  degree : P.totalDegree ≤ s
  height : ∀ m, (P.coeff m).natAbs ≤ D
  nz : P ≠ 0
  add : ∀ x y, eval₂Hom (Int.castRingHom ℝ) (M.law.coord (x*y)) P =
    eval₂Hom (Int.castRingHom ℝ) (M.law.coord x) P +
    eval₂Hom (Int.castRingHom ℝ) (M.law.coord y) P

namespace HorizontalForm

variable (w : HorizontalForm M s D)

def realPoly := MvPolynomial.map (Int.castRingHom ℝ) w.P

def value (x : M.G) := eval (M.law.coord x) w.realPoly

def coefficient (i : Fin p.dim) := eval (Pi.single i (1:ℤ)) w.P

theorem degree_real : w.realPoly.totalDegree ≤ s :=
  Finset.sup_le fun _ hm =>
    (le_totalDegree (support_map_subset (Int.castRingHom ℝ) w.P hm)).trans w.degree

theorem value_add (x y : M.G) : w.value (x*y) = w.value x + w.value y := by
  simp only [value,realPoly,eval_map]
  exact w.add _ _

theorem value_one : w.value 1 = 0 := by
  have h := w.value_add 1 1
  rw [one_mul] at h
  linarith

theorem value_inv (x : M.G) : w.value (x⁻¹) = -w.value x := by
  have h := w.value_add x x⁻¹
  rw [mul_inv_cancel,w.value_one] at h
  linarith

theorem value_nat (x : M.G) (n : ℕ) : w.value (x^n) = n * w.value x := by
  induction n with
  | zero => simp [value_one]
  | succ n ih =>
    rw [pow_succ,w.value_add,ih,Nat.cast_succ,add_mul,one_mul]

theorem value_gen (h : NilSize M s D) (i : Fin p.dim) :
    w.value (M.gen i) = (w.coefficient i : ℝ) := by
  have he : Pi.single i (1:ℝ) = fun j => (((Pi.single i 1 : Fin p.dim → ℤ) j : ℤ):ℝ) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [value,realPoly,eval_map,h.gen,he,coefficient]
  exact cast_eval _ _

theorem value_line (h : NilSize M s D) (i : Fin p.dim) (t : ℝ) :
    w.value (line M i t) = t * (w.coefficient i:ℝ) := by
  let Q := specialize (RingHom.id ℝ) w.realPoly (linePoly (p := p) i)
  have he (t : ℝ) : Q.eval t = w.value (line M i t) := by
    unfold Q value
    rw [eval_specialize,line]
    rw [Equiv.apply_symm_apply]
    rfl
  have hq : Q = Polynomial.X * Polynomial.C (w.coefficient i:ℝ) := by
    apply on_naturals
    intro n
    rw [he,line_nat _ h.exactAction,w.value_nat,w.value_gen h,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C]
  rw [← he,hq,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]

theorem has_pivot (h : NilSize M s D) : ∃ i, w.coefficient i ≠ 0 := by
  by_contra! hall
  have hz (x : M.G) (hx : x ∈ M.lattice) : w.value x = 0 := by
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [w.value_gen h,hall,Int.cast_zero]
    | one => exact w.value_one
    | mul x y _ _ hx hy => rw [w.value_add,hx,hy,add_zero]
    | inv x _ hx => rw [w.value_inv,hx,neg_zero]
  apply w.nz
  apply MvPolynomial.funext
  intro x
  let v (i) := (x i:ℝ)
  have hv : M.law.coord.symm v ∈ M.lattice := by
    apply (h.integral _).mpr
    intro i
    exact ⟨x i,by rw [Equiv.apply_symm_apply]⟩
  have ht := hz _ hv
  rw [value,realPoly,Equiv.apply_symm_apply,eval_map] at ht
  rw [map_zero]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_zero,← cast_eval w.P x]
  exact ht

theorem last_pivot (h : NilSize M s D) :
    ∃ i, w.coefficient i ≠ 0 ∧ ∀ j, i < j → w.coefficient j = 0 := by
  obtain ⟨j,hj⟩ := w.has_pivot h
  let S := Finset.univ.filter (fun i => w.coefficient i ≠ 0)
  have hs : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩⟩
  refine ⟨S.max' hs,(Finset.mem_filter.mp (S.max'_mem hs)).2,?_⟩
  intro i hi
  by_contra hne
  exact hi.not_ge (S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hne⟩))

end HorizontalForm
end SarnakK.PrimeTransfer
