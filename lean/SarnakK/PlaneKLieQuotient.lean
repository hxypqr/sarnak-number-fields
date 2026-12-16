module

public import SarnakK.PlaneKLieScale

/-!
# The quotient metric and polynomial orbits

We specialize the two infima in the Mal'cev metric of Leng, Sah and
Sawhney, Definition 3.4. The upper estimate uses a single link between
the given representatives. The derivatives in Definition 2.5 are
written using lists of increments in the degree filtration of ℤ.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open Malcev PrimeTransfer PrimeTransfer.MarkWave MvPolynomial
open scoped Classical BigOperators

variable {σ : Type} {r s M D a b n : ℕ}

variable {T : Series} {P : ℕ}

namespace Model
variable (A : Model T r s M)

inductive Chain : A.G → A.G → ℝ → Prop
  | link (x y : A.G) : Chain x y (min ‖A.coord (x*y⁻¹)‖ ‖A.coord (y*x⁻¹)‖)
  | join {x y z : A.G} {a b : ℝ} : Chain x y a → Chain y z b → Chain x z (a+b)

def length (x y : A.G) : ℝ := sInf {c : ℝ | A.Chain x y c}

def quotientLength (x y : A.G ⧸ A.lattice) : ℝ :=
  sInf {c : ℝ | ∃ u v : A.G, (u : A.G ⧸ A.lattice) = x ∧
    (v : A.G ⧸ A.lattice) = y ∧ A.length u v = c}

theorem chain_nonneg {x y : A.G} {a : ℝ} (h : A.Chain x y a) : 0 ≤ a := by
  induction h with
  | link => exact le_min (norm_nonneg _) (norm_nonneg _)
  | join _ _ h₁ h₂ => exact add_nonneg h₁ h₂

theorem length_nonneg (x y : A.G) : 0 ≤ A.length x y :=
  le_csInf ⟨_,Chain.link x y⟩ fun _ h => A.chain_nonneg h

theorem quotient_le (x y : A.G) :
    A.quotientLength x y ≤ ‖A.coord (x*y⁻¹)‖ := by
  calc
    _ ≤ A.length x y := by
      refine csInf_le ⟨0,?_⟩ ⟨x,y,rfl,rfl,rfl⟩
      rintro _ ⟨u,v,_,_,rfl⟩
      exact A.length_nonneg _ _
    _ ≤ min ‖A.coord (x*y⁻¹)‖ ‖A.coord (y*x⁻¹)‖ :=
      csInf_le ⟨0,fun _ h => A.chain_nonneg h⟩ (Chain.link x y)
    _ ≤ _ := min_le_left _ _

structure Observable (F : A.G ⧸ A.lattice → ℂ) : Prop where
  bound : ∀ x, ‖F x‖ ≤ M
  lip : ∀ x y, ‖F x - F y‖ ≤ M * A.quotientLength x y

def differences (g : ℤ → A.G) : List ℤ → ℤ → A.G
  | [] => g
  | h :: l => fun n => differences g l (n+h) * (differences g l n)⁻¹

def PolynomialOrbit (g : ℤ → A.G) : Prop :=
  ∀ l n i, A.B.wt i < l.length → A.log (A.differences g l n) i = 0

variable (hs : 0 < s) (h : Controls A.B D (Sum.elim A.B.wt A.B.wt))
    (h' : Controls A.B D A.B.wt) (ht : T.Admissible D)
    (hP : (D^(expense r s T * s))^2 ≤ P)

theorem test {F : A.G ⧸ A.lattice → ℂ} (hf : A.Observable F) (hm : M ≤ P) :
    (A.table hs h h' ht hP).BoundedTest (fun x : A.G => F x) := by
  constructor
  · change ∀ x : A.G, ‖F x‖ ≤ P
    exact fun x => (hf.bound x).trans (Nat.cast_le.mpr hm)
  · change ∀ x a : A.G, ChainLaw.IntegralAt A.coord a → F (x*a) = F x
    intro x a ha
    apply congrArg F
    symm
    apply QuotientGroup.eq.mpr
    rw [inv_mul_cancel_left]
    exact (A.mem_lattice _).mpr ha
  change ∀ x y : A.G, ‖F x - F y‖ ≤ (P:ℝ)*‖A.coord (x*y⁻¹)‖
  intro x y
  refine (hf.lip x y).trans ((mul_le_mul_of_nonneg_left (A.quotient_le x y)
    (Nat.cast_nonneg _)).trans ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (norm_nonneg _)

theorem iterates (g : ℤ → A.G) (k : ℕ) :
    (Table.diff (T:=A.table hs h h' ht hP))^[k] g =
      A.differences g (List.replicate k 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    let d : (ℤ → A.G) → ℤ → A.G := Table.diff (T:=A.table hs h h' ht hP)
    exact (Function.iterate_succ_apply' d k g).trans (congrArg d ih)

theorem adapted {g : ℤ → A.G} (hg : A.PolynomialOrbit g) :
    (A.table hs h h' ht hP).Adapted g := by
  intro k _ i hi n
  rw [A.iterates]
  exact second_layer T A.B (x:=A.log (A.differences g (List.replicate k 1) n))
    (fun j hj => hg _ _ _ (by simpa using hj)) i hi

end Model
end SarnakK.Hecke.CoordinateInverse.Lie
