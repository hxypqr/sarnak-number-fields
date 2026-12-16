module

public import SarnakK.RowSignRealPull
public import SarnakK.RowSignBlocks
public import SarnakK.RowSignTerminal

/-!
# A simultaneous polynomial correction over a single integer denominator
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Overlap
open ColourMatrix (column applyReal IntegralOver)
variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {e : Coordinates K} {d r n : ℕ}

def realPoly {σ : Type} (p : MvPolynomial σ ℤ) : MvPolynomial σ ℝ :=
  MvPolynomial.map (Int.castRingHom ℝ) p

theorem realPoly_degree {σ : Type} (p : MvPolynomial σ ℤ) :
    (realPoly p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem realPoly_zero {σ : Type} (p : MvPolynomial σ ℤ) :
    (realPoly p).coeff 0 = (p.coeff 0:ℝ) := by rw [realPoly,coeff_map]; rfl

theorem realPoly_eval {σ : Type} (p : MvPolynomial σ ℤ) (x : σ → ℝ) :
    eval x (realPoly p) = eval₂Hom (Int.castRingHom ℝ) x p := by
  rw [realPoly,eval_map]
  rfl

theorem realPull_map (e : Coordinates K) (a : 𝓞 K) (p : Poly) :
    realPull e a (realPoly p) = realPoly (Horizontal.pull e a p) :=
  (subst_map (Int.castRingHom ℝ) (multBase e a) p).symm

theorem realPull_zero (e : Coordinates K) (a : 𝓞 K) (p : PolyR) :
    (realPull e a p).coeff 0 = p.coeff 0 := by
  have h := realPull_eval e a p 0
  rw [map_zero,eval_zero] at h
  exact h

theorem realPoly_block {σ : Type} (p : MvPolynomial σ ℤ) (d : ℕ) :
    block d (realPoly p) = column (block d p) := by
  funext m
  rw [block,realPoly,coeff_map]
  rfl

theorem combine_integral {σ : Type} [Fintype σ] (v : Blocks σ ℝ d)
    (h : ∀ j, IntegralOver (n:ℤ) (v j)) :
    ∃ p : MvPolynomial σ ℤ, p.totalDegree ≤ d ∧ p.coeff 0 = 0 ∧
      C (n:ℝ) * combine v = realPoly p := by
  choose u hu using h
  refine ⟨combine u,combine_degree _,combine_zero _,?_⟩
  have hp : (C (n:ℝ) * combine v).totalDegree ≤ d :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact combine_degree v)
  apply blocks_ext hp ((realPoly_degree _).trans (combine_degree _))
  · rw [coeff_C_mul,combine_zero,mul_zero,realPoly_zero,combine_zero,Int.cast_zero]
  funext j
  rw [blocks,blocks,realPoly_block,show block (j.val+1) (combine u) = u j from
    congrFun (blocks_combine u) j]
  rw [← hu,Int.cast_natCast]
  funext m
  rw [block,coeff_C_mul,Pi.smul_apply,smul_eq_mul]
  exact congrArg (fun a : ℝ => (n:ℝ)*a) (congrFun (congrFun (blocks_combine v) j) m)

end SarnakK.SimLift
