module

public import SarnakK.DetectKNonlinear

/-! # Logarithmic charts with an algebra of polynomial curves through the identity -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators


open Subgroup
open scoped commutatorElement

variable {G Y : Type} [Group G] [Group Y] {i j k n m : ℕ}

open Polynomial Interpolation
variable {I : Type} [Fintype I]


structure Model (G I : Type) [Group G] where
  log : G ≃ (I → ℝ)
  one : log 1 = 0
  plus : ∀ (v : I → ℝ) (s t : ℝ),
    log.symm ((s+t) • v) = log.symm (s • v)*log.symm (t • v)
  trace : (ℕ → G) → (I → ℝ) → Prop
  powers : ∀ x, trace (fun n => x^n) (log x)
  mul : ∀ {f g u v}, trace f u → trace g v → trace (f*g) (u+v)
  inv : ∀ {f u}, trace f u → trace f⁻¹ (-u)
  read : ∀ {f u}, trace f u → ∀ i, ∃ p : Polynomial ℝ,
    p.coeff 1 = u i ∧ ∀ n : ℕ, log (f n) i = p.eval (n:ℝ)


namespace Model

variable {C : Model G I} {x y : G} {f g : ℕ → G} {u v : I → ℝ}


omit [Fintype I] in
theorem exp_zero (C : Model G I) : C.log.symm 0 = 1 := C.log.symm_apply_eq.mpr C.one.symm

omit [Fintype I] in
theorem exp_add (C : Model G I) (v : I → ℝ) (a b : ℝ) :
    C.log.symm (a • v) * C.log.symm (b • v) = C.log.symm ((a+b) • v) :=
  (C.plus v a b).symm

omit [Fintype I] in
theorem exp_neg (C : Model G I) (v : I → ℝ) : C.log.symm (-v) = (C.log.symm v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  simpa only [add_neg_cancel,zero_smul,C.exp_zero,neg_smul,one_smul] using C.exp_add v 1 (-1)

omit [Fintype I] in
theorem log_inv (C : Model G I) (x : G) : C.log x⁻¹ = - C.log x := by
  apply C.log.symm.injective
  rw [Equiv.symm_apply_apply, C.exp_neg, Equiv.symm_apply_apply]

omit [Fintype I] in
theorem exp_nat (C : Model G I) (v : I → ℝ) (n : ℕ) : C.log.symm ((n:ℝ) • v) = (C.log.symm v)^n := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_smul,C.exp_zero,pow_zero]
  | succ n ih => rw [Nat.cast_add,Nat.cast_one,C.plus,ih,one_smul,pow_succ]

omit [Fintype I] in
theorem log_pow (C : Model G I) (x : G) (n : ℕ) : C.log (x^n) = (n:ℝ) • C.log x := by
  apply C.log.symm.injective
  rw [Equiv.symm_apply_apply,C.exp_nat,Equiv.symm_apply_apply]

theorem trace_mem (h : C.trace f u) {V : Submodule ℝ (I → ℝ)}
    (hf : ∀ n, C.log (f n) ∈ V) : u ∈ V := by
  choose p hp hp' using C.read h
  let d := Finset.univ.sup fun i => (p i).natDegree
  have hd (i : I) : (p i).natDegree ≤ d :=
    Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i)
  have he : u = ∑ i ∈ Finset.range (d+1), (Interpolation.gridWeight d 1 i:ℝ) • C.log (f (i+1)) := by
    funext j
    rw [← hp,← blend_coeff (hd j) (hp' j) 1]
    simp only [blend,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact V.sum_mem fun _ _ => V.smul_mem _ (hf _)

end Model
end SarnakK.PrimeTransfer.MarkWave.OneParameter
