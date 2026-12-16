module

public import SarnakK.RowSignPowers
public import SarnakK.PolynomialEntries

/-!
# Integral multiplication in the given lattice coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw ColourMatrix

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)

/-- Matrix of multiplication, acting on the integral variables. -/
def multBase (e : Coordinates K) (x : 𝓞 K) : Matrix J J ℤ :=
  Matrix.of fun i j => e (x * timeBasis e j) i

theorem time_decomp (e : Coordinates K) (x : 𝓞 K) :
    (∑ i, (e x i) • timeBasis e i) = x := by
  apply e.injective
  funext j
  simp only [map_sum,map_zsmul,Finset.sum_apply,timeBasis,AddEquiv.apply_symm_apply,
    Pi.smul_apply,Pi.single_apply,smul_ite,smul_zero]
  simp

theorem multBase_mul (e : Coordinates K) (x y : 𝓞 K) :
    multBase e (x*y) = multBase e x * multBase e y := by
  ext i j
  rw [Matrix.mul_apply]
  change e (x*y*timeBasis e j) i = _
  rw [mul_assoc,← time_decomp e (y*timeBasis e j),Finset.mul_sum,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm,map_zsmul,Pi.smul_apply,zsmul_eq_mul,mul_comm]
  rfl

theorem multBase_nat (e : Coordinates K) (n : ℕ) :
    multBase e (n:𝓞 K) = Matrix.diagonal (fun _ => (n:ℤ)) := by
  ext i j
  change e ((n:𝓞 K) * timeBasis e j) i = _
  rw [← nsmul_eq_mul,map_nsmul,Pi.smul_apply,nsmul_eq_mul,timeBasis,e.apply_symm_apply]
  simp [Pi.single_apply,Matrix.diagonal_apply]

def pullMatrix (e : Coordinates K) (d : ℕ) (x : 𝓞 K) := symPower d (multBase e x)

theorem pullMatrix_colour (e : Coordinates K) (d : ℕ) : ColourMatrix (pullMatrix e d) d := by
  constructor
  · intro a b
    rw [mul_comm,pullMatrix,multBase_mul,symPower_mul]
    rfl
  intro n
  rw [pullMatrix,multBase_nat,symPower_diagonal]
  ext i j
  have hw : weight (fun _ : J => (n:ℤ)) i = (n:ℤ)^d := by
    obtain ⟨z,hz⟩ := weight_factor (R := ℤ) i
    simp [hz]
  by_cases h : i = j
  · subst j
    simp [hw]
  simp [h]

theorem pullMatrix_polynomial (e : Coordinates K) (d : ℕ) : PolynomialEntries (pullMatrix e d) := by
  let f : J × J → 𝓞 K →+ ℤ := fun a =>
    { toFun := fun x => multBase e x a.1 a.2
      map_zero' := by simp [multBase]
      map_add' := by intro x y; simp [multBase,add_mul] }
  let X' : Matrix J J (MvPolynomial (J × J) ℤ) := Matrix.of fun i j => X (i,j)
  apply polynomial_entries_of_eval f (symPower d X')
  intro x i j
  let g := MvPolynomial.eval fun k => f k x
  have h : X'.map g = multBase e x := by
    ext i j
    rw [Matrix.map_apply,show X' i j = X (i,j) from rfl]
    exact eval_X _
  exact congrArg (fun M => M i j) ((symPower_map d g X').trans (congrArg _ h)).symm

theorem pullMatrix_block (e : Coordinates K) (d : ℕ) (a : 𝓞 K) (p : MvPolynomial J ℤ) :
    block d (Horizontal.pull e a p) = pullMatrix e d a *ᵥ block d p :=
  block_subst d (multBase e a) p

end SarnakK.SimLift
