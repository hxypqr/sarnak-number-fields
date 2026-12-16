module

public import SarnakK.PlaneKCubicGroup
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The filtered coordinates of a cubic jet

The translation and matrix entries have weight one, the linear
coefficients weight two and the constant term weight three.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Cubic
open Malcev PrimeTransfer Heisenberg
open scoped Classical BigOperators

variable {r D : ℕ}

abbrev Ind (r : ℕ) := Fin r ⊕ (Fin r × Fin r) ⊕ Fin r ⊕ Unit

def xx (i : Fin r) : Ind r := .inl i
def aa (i j : Fin r) : Ind r := .inr (.inl (i,j))
def yy (i : Fin r) : Ind r := .inr (.inr (.inl i))
def zz (r : ℕ) : Ind r := .inr (.inr (.inr ()))

def wt : Ind r → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

theorem wt_bounds (i : Ind r) : 0 < wt i ∧ wt i ≤ 3 := by
  rcases i with i|i|i|i <;> simp [wt]

def dim (r : ℕ) := (r+1)^2

def baseOrder (r : ℕ) : Fin (dim r) ≃ Ind r :=
  (Fintype.equivFinOfCardEq (α := Ind r) (show Fintype.card (Ind r) = dim r by
    simp [Ind,dim]; ring)).symm

def ordered (r : ℕ) : Fin (dim r) ≃ Ind r :=
  (Tuple.sort (wt ∘ baseOrder r)).trans (baseOrder r)

def weight (i : Fin (dim r)) := wt (ordered r i)

theorem sorted (r : ℕ) : Monotone (@weight r) := by
  unfold weight ordered
  exact Tuple.monotone_sort (wt ∘ baseOrder r)

def read (b : H r) : Ind r → ℝ
  | .inl i => b.x i
  | .inr (.inl (i,j)) => b.a i j
  | .inr (.inr (.inl i)) => b.y i
  | .inr (.inr (.inr _)) => b.z

def pack (u : Ind r → ℝ) : H r :=
  ⟨fun i => u (xx i),fun i j => u (aa i j),fun i => u (yy i),u (zz r)⟩

theorem read_pack (u : Ind r → ℝ) : read (pack u) = u := by
  funext i
  rcases i with i|⟨i,j⟩|i|⟨⟩ <;> rfl

def coord (r : ℕ) : H r ≃ Space (dim r) where
  toFun b := read b ∘ ordered r
  invFun u := pack (u ∘ (ordered r).symm)
  left_inv b := by
    dsimp only
    rw [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
    rfl
  right_inv u := by
    dsimp only
    rw [read_pack,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]

theorem coord_one (r : ℕ) : coord r 1 = 0 := by
  have h : read (1:H r) = 0 := by
    funext i
    rcases i with i|⟨i,j⟩|i|⟨⟩ <;> rfl
  change read (1:H r) ∘ ordered r = 0
  rw [h]
  rfl

theorem read_eq (b : H r) (i : Ind r) :
    coord r b ((ordered r).symm i) = read b i := congrArg (read b) ((ordered r).apply_symm_apply i)

theorem read_bound (b : H r) (i : Ind r) : |read b i| ≤ ‖coord r b‖ := by
  rw [← read_eq]
  exact abs_coord _ _

end SarnakK.Hecke.CoordinateInverse.Cubic
