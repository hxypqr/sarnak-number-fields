module

public import SarnakK.PlaneKLieModel
public import SarnakK.HeckeBridgeCoefficientGrid

/-! # Linearizing powers by interpolation on the associated graded space -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke.CoordinateInverse.Lie
open Malcev PrimeTransfer PrimeTransfer.MarkWave Lifting Interpolation
open scoped Classical BigOperators

variable {r s M D n k t a b : ℕ} {T : Series} {B : StructureConstants r s M}

section
variable {E : Type} [CommRing E] [Algebra ℚ E]
    (T : Series) (B : StructureConstants r s M)

def iterMul (v : Fin r → E) : ℕ → Fin r → E
  | 0 => 0
  | j+1 => bch T B (iterMul v j) v

def slope (t : ℕ) (v : Fin r → E) (i : Fin r) :=
  ∑ j ∈ Finset.range (t+1), algebraMap ℚ E (gridWeight t 1 j) * iterMul T B v (j+1) i

def revertSlope (t : ℕ) (v : Fin r → E) : ℕ → Fin r → E
  | 0 => 0
  | j+1 =>
    let z := revertSlope t v j
    z + v - slope T B t z

def fromSlope (t : ℕ) (v : Fin r → E) := revertSlope T B t v s

variable {E' : Type} [CommRing E'] [Algebra ℚ E'] (f : E →ₐ[ℚ] E') (v : Fin r → E)

theorem iterMul_map (j : ℕ) :
    f ∘ iterMul T B v j = iterMul T B (f ∘ v) j := by
  induction j with
  | zero => funext; simp only [iterMul,Function.comp_apply,Pi.zero_apply,map_zero]
  | succ j ih => rw [iterMul,iterMul,bch_map,ih]

theorem slope_map (t : ℕ) : f ∘ slope T B t v = slope T B t (f ∘ v) := by
  funext i
  simp only [Function.comp_apply,slope,map_sum,map_mul,AlgHom.commutes]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) (congrFun (iterMul_map T B f v (j+1)) i)

theorem revertSlope_map (t k : ℕ) :
    f ∘ revertSlope T B t v k = revertSlope T B t (f ∘ v) k := by
  induction k with
  | zero => funext; simp only [revertSlope,Function.comp_apply,Pi.zero_apply,map_zero]
  | succ j ih =>
    have he := slope_map T B f (revertSlope T B t v j) t
    rw [ih] at he
    funext i
    simp only [revertSlope,Function.comp_apply,Pi.sub_apply,Pi.add_apply,map_sub,map_add]
    rw [show f (revertSlope T B t v j i) = _ from congrFun ih i,
      show f (slope T B t (revertSlope T B t v j) i) = _ from congrFun he i]

theorem fromSlope_map (t : ℕ) :
    f ∘ fromSlope T B t v = fromSlope T B t (f ∘ v) :=
  revertSlope_map T B f v t s
end

variable {x y : Fin r → ℝ}

theorem Agree.iter {k : ℕ} (h : Agree B k x y) (T : Series) (j : ℕ) :
    Agree B k (iterMul T B x j) (iterMul T B y j) := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih => exact ih.bch h T

theorem Agree.iter_delta (h : Agree B k x y) (T : Series) (j : ℕ)
    (i : Fin r) (hi : B.wt i ≤ k+1) :
    iterMul T B x j i - iterMul T B y j i = (j:ℝ)*(x i-y i) := by
  induction j with
  | zero => simp [iterMul]
  | succ j ih =>
    rw [iterMul,iterMul,Lie.bch,Lie.bch,(h.iter T j).series h T i hi,Nat.cast_succ]
    linarith only [ih]

theorem Agree.slope_delta (h : Agree B k x y) (T : Series) (ht : 0 < t)
    (i : Fin r) (hi : B.wt i ≤ k+1) :
    slope T B t x i - slope T B t y i = x i-y i := by
  rw [slope,slope,← Finset.sum_sub_distrib]
  calc
    _ = blend t 1 (fun n => (x i-y i)*(n:ℝ)^1) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_sub,h.iter_delta T (j+1) i hi]
      dsimp only
      change (gridWeight t 1 j:ℝ)*_ = _
      ring
    _ = _ := by rw [blend_moment (show 1 ≤ t from ht),ite_eq_left rfl]

end SarnakK.Hecke.CoordinateInverse.Lie
