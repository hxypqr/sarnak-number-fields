module

public import SarnakK.PlaneKLiePolynomials

/-!
# Mal'cev models in exponential coordinates

The structural data involve the logarithm, an adapted basis in increasing
weight order, rational Lie brackets and the integer lattice in ordered
exponential coordinates. The second-kind group laws are derived.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open Malcev PrimeTransfer PrimeTransfer.MarkWave MvPolynomial
open scoped Classical BigOperators

variable {σ : Type} {r s M D a b n : ℕ}

variable {T : Series}

def orderedExp {G : Type} [Group G] (log : G ≃ (Fin r → ℝ)) (v : Fin r → ℝ) : ℕ → G
  | 0 => 1
  | k+1 => orderedExp log v k * log.symm (axis v k)

structure Model (T : Series) (r s M : ℕ) where
  G : Type
  [group : Group G]
  B : StructureConstants r s M
  log : G ≃ (Fin r → ℝ)
  one : log 1 = 0
  inv : ∀ x, log (x⁻¹) = -log x
  mul : ∀ x y, log (x*y) = bch T B (log x) (log y)
  lattice : Subgroup G
  integral : ∀ x, x ∈ lattice ↔ ∃ v : Fin r → ℤ,
    x = orderedExp log (fun i => (v i:ℝ)) r

attribute [instance] Model.group

namespace Model

variable (A : Model T r s M)

def coord : A.G ≃ (Fin r → ℝ) := A.log.trans (changeBasis T A.B).symm

theorem coord_eq (x : A.G) : A.coord x = toSecond T A.B (A.log x) := rfl

theorem log_eq (x : A.G) : A.log x = toFirst T A.B (A.coord x) :=
  (first_second T A.B (A.log x)).symm

theorem coord_one : A.coord 1 = 0 := by rw [coord_eq,A.one,second_zero]

theorem log_exp (v : Fin r → ℝ) (k : ℕ) :
    A.log (orderedExp A.log v k) = ordered T A.B v k := by
  induction k with
  | zero => exact A.one
  | succ k ih => rw [orderedExp,A.mul,ih,Equiv.apply_symm_apply,ordered]

theorem coord_exp (v : Fin r → ℝ) : A.coord (orderedExp A.log v r) = v := by
  rw [coord_eq,A.log_exp]
  exact second_first T A.B v

theorem mem_lattice (x : A.G) : x ∈ A.lattice ↔ ChainLaw.IntegralAt A.coord x := by
  rw [A.integral]
  constructor
  · rintro ⟨v,rfl⟩ i
    exact ⟨v i,congrFun (A.coord_exp _) i⟩
  intro h
  choose v hv using h
  exact ⟨v,A.coord.injective ((funext hv).trans (A.coord_exp _).symm)⟩

theorem closed : ChainLaw.Closed A.coord := fun _ _ hx hy =>
  (A.mem_lattice _).mp (A.lattice.mul_mem ((A.mem_lattice _).mpr hx) ((A.mem_lattice _).mpr hy))

theorem mulLaw (x y : A.G) (i : Fin r) :
    A.coord (x*y) i =
      (mulPoly T A.B i).eval₂ (algebraMap ℚ ℝ) (Sum.elim (A.coord x) (A.coord y)) := by
  rw [coord_eq,A.mul,A.log_eq x,A.log_eq y]
  exact (congrFun (mulPoly_eval T A.B (A.coord x) (A.coord y)) i).symm

theorem invLaw (x : A.G) (i : Fin r) :
    A.coord (x⁻¹) i = (invPoly T A.B i).eval₂ (algebraMap ℚ ℝ) (A.coord x) := by
  rw [coord_eq,A.inv,A.log_eq x]
  exact (congrFun (invPoly_eval T A.B (A.coord x)) i).symm

def law (h : Controls A.B D (Sum.elim A.B.wt A.B.wt)) (h' : Controls A.B D A.B.wt)
    (ht : T.Admissible D) : GradedGroup A.G r where
  coord := A.coord
  weight := A.B.wt
  positive := A.B.pos
  mulPoly := mulPoly T A.B
  invPoly := invPoly T A.B
  mulLaw := A.mulLaw
  invLaw := A.invLaw
  mulDegree i := (mulPoly_bound h ht i).degree
  invDegree i := (invPoly_bound h' ht i).degree

def table {P : ℕ} (hs : 0 < s) (h : Controls A.B D (Sum.elim A.B.wt A.B.wt))
    (h' : Controls A.B D A.B.wt) (ht : T.Admissible D)
    (hP : (D^(expense r s T * s))^2 ≤ P) : Table r s P where
  G := A.G
  group := inferInstance
  law := A.law h h' ht
  zero := A.coord_one
  sorted := A.B.order
  closed := A.closed
  positive := hs
  bound := A.B.bound
  product i := ((mulPoly_bound h ht i).cost.mono (one_le_two.trans h.two)
    (Nat.mul_le_mul_left _ (A.B.bound i))).height (one_le_two.trans h.two) hP
  inverse i := ((invPoly_bound h' ht i).cost.mono (one_le_two.trans h.two)
    (Nat.mul_le_mul_left _ (A.B.bound i))).height (one_le_two.trans h.two) hP

end Model
end SarnakK.Hecke.CoordinateInverse.Lie
