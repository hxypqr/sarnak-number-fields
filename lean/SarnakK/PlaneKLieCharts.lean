module

public import SarnakK.PlaneKLieFirst

/-!
# Symbolic change of coordinates

The map to logarithmic coordinates is the ordered BCH product of
the coordinate axes. The inverse takes one correction per weight.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open Malcev PrimeTransfer PrimeTransfer.MarkWave MvPolynomial
open scoped Classical BigOperators

variable {σ : Type} {r s M D a b n : ℕ}

variable {A : Type} [CommRing A] [Algebra ℚ A]
    (T : Series) (B : StructureConstants r s M)

def axis (x : Fin r → A) (k : ℕ) (i : Fin r) := if i.val = k then x i else 0

def ordered (x : Fin r → A) : ℕ → Fin r → A
  | 0 => 0
  | k+1 => bch T B (ordered x k) (axis x k)

def toFirst (x : Fin r → A) := ordered T B x r

def solve (x : Fin r → A) : ℕ → Fin r → A
  | 0 => 0
  | k+1 =>
    let z := solve x k
    z + x - toFirst T B z

def toSecond (x : Fin r → A) := solve T B x s

section
variable {A' : Type} [CommRing A'] [Algebra ℚ A']
    (f : A →ₐ[ℚ] A') (x : Fin r → A)

theorem axis_map (k : ℕ) : f ∘ axis x k = axis (f ∘ x) k := by
  funext i
  simp only [axis,Function.comp_apply,apply_ite f,map_zero]

theorem ordered_map (k : ℕ) : f ∘ ordered T B x k = ordered T B (f ∘ x) k := by
  induction k with
  | zero => funext; simp only [ordered,Function.comp_apply,Pi.zero_apply,map_zero]
  | succ k ih => rw [ordered,ordered,bch_map,ih,axis_map]

theorem first_map : f ∘ toFirst T B x = toFirst T B (f ∘ x) := ordered_map T B f x _

theorem solve_map (k : ℕ) : f ∘ solve T B x k = solve T B (f ∘ x) k := by
  induction k with
  | zero => funext; simp only [solve,Function.comp_apply,Pi.zero_apply,map_zero]
  | succ k ih =>
    have hf := first_map T B f (solve T B x k)
    rw [ih] at hf
    funext i
    have h₀ := congrFun ih i
    have h₁ := congrFun hf i
    rw [Function.comp_apply] at h₀ h₁
    simp only [solve,Function.comp_apply,Pi.sub_apply,Pi.add_apply,map_add,map_sub,h₀,h₁]

theorem second_map : f ∘ toSecond T B x = toSecond T B (f ∘ x) := solve_map T B f x _

end

variable {B T} [Fintype σ] {w : σ → ℕ} {x : Fin r → MvPolynomial σ ℚ}
    (hD : Controls B D w) (ht : T.Admissible D) (hx : Family B D n w x)

include hx

omit [Fintype σ] in
theorem axis_bound (k : ℕ) : Family B D n w (axis x k) := by
  intro i
  unfold axis
  split
  · exact hx i
  exact Fits.zero

include hD ht

theorem ordered_bound (k : ℕ) : Family B D (n+k*(T.cost+2)) w (ordered T B x k) := by
  have hd := one_le_two.trans hD.two
  induction k with
  | zero => exact Family.zero
  | succ k ih =>
    rw [ordered,Nat.succ_mul]
    exact (bch_bound hD ih ((axis_bound hx k).mono hd (by omega)) ht).mono hd (by omega)

theorem first_bound : Family B D (n+r*(T.cost+2)) w (toFirst T B x) := ordered_bound hD ht hx _

theorem solve_bound (k : ℕ) :
    Family B D (n+k*(r*(T.cost+2)+2)) w (solve T B x k) := by
  have hd := one_le_two.trans hD.two
  induction k with
  | zero => exact Family.zero
  | succ k ih =>
    rw [solve,Nat.succ_mul]
    let l := n + k*(r*(T.cost+2)+2) + r*(T.cost+2)+1
    have h₀ := ih.add (hx.mono hd (by omega)) hD.two
    have h₁ := first_bound hD ht ih
    exact ((h₀.mono hd (show _ ≤ l by unfold l; omega)).sub
      (h₁.mono hd (by unfold l; omega)) hD.two).mono hd (by unfold l; omega)

theorem second_bound :
    Family B D (n+s*(r*(T.cost+2)+2)) w (toSecond T B x) := solve_bound hD ht hx _

end SarnakK.Hecke.CoordinateInverse.Lie
