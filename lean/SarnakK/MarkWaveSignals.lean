module

public import SarnakK.MarkWaveTracks

/-!
# Quotient signals, product maps, and the tuple observable
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}

namespace PolynomialSpace

abbrev Cosets (X : PolynomialSpace e) := X.G ⧸ X.lattice

def left (X Y : PolynomialSpace e) : (X.product Y).Cosets → X.Cosets :=
  Quotient.lift (s := QuotientGroup.leftRel (X.product Y).lattice)
    (fun a => QuotientGroup.mk a.1) (fun _ _ h =>
      QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp h).1)

def right (X Y : PolynomialSpace e) : (X.product Y).Cosets → Y.Cosets :=
  Quotient.lift (s := QuotientGroup.leftRel (X.product Y).lattice)
    (fun a => QuotientGroup.mk a.2) (fun _ _ h =>
      QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp h).2)

def component {J : Type} [Fintype J] (Z : J → PolynomialSpace e) (j : J) :
    (tuple Z).Cosets → (Z j).Cosets :=
  Quotient.lift (s := QuotientGroup.leftRel (tuple Z).lattice)
    (fun a => QuotientGroup.mk (a j)) (fun _ _ h =>
      QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply.mp h) j (Set.mem_univ j)))

end PolynomialSpace

structure GroupSignal (e : Coordinates K) where
  space : PolynomialSpace e
  read : space.Cosets → ℂ
  unit : ∀ x, ‖read x‖ ≤ 1

structure GroupPath (e : Coordinates K) extends GroupSignal e where
  path : 𝓞 K → space.G
  mem : path ∈ space.paths

namespace GroupSignal

def realization (e : Coordinates K) (b : Letter) (M : Realization b.data) :
    GroupSignal e where
  space := PolynomialSpace.realization e M
  read := M.descend b.obs
  unit := M.descend_unit b.obs

def fibre (Z : GroupSignal e) (r : ℕ) : Fibre K where
  X := Z.space.Cosets
  paths := (fun (f : 𝓞 K → Z.space.G) v => (QuotientGroup.mk (f v) : Z.space.Cosets)) '' Z.space.paths
  read := Z.read
  bounded := Z.unit
  rank := r

end GroupSignal

namespace GroupPath

def track (Z : GroupPath e) (N : ℕ) : Track ↥(cube e N) where
  Y := Z.space.Cosets
  atSite v := QuotientGroup.mk (Z.path v.val)
  read := Z.read
  bounded := Z.unit

def signal (Z : GroupPath e) (v : 𝓞 K) := Z.read (QuotientGroup.mk (Z.path v))

def phase (Z : GroupPath e) (a : ℂ) (ha : ‖a‖ ≤ 1) : GroupPath e where
  space := Z.space
  path := Z.path
  mem := Z.mem
  read x := a * Z.read x
  unit x := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (Z.unit _)

def constant (e : Coordinates K) : GroupPath e where
  space := PolynomialSpace.trivial e
  path _ := ()
  mem := Subgroup.mem_top _
  read _ := 1
  unit _ := norm_one.le

variable {n : ℕ}

def tuple (Z : Fin n → GroupPath e) (hn : 0 < n) : GroupPath e where
  space := PolynomialSpace.tuple (fun i => (Z i).space)
  path v i := (Z i).path v
  mem i := (Z i).mem
  read x := (n:ℝ)⁻¹ • ∑ i, (Z i).read (PolynomialSpace.component (fun j => (Z j).space) i x)
  unit _ := Witness.mean_bound hn (fun i => (Z i).unit _)

theorem tuple_signal (Z : Fin n → GroupPath e) (hn : 0 < n) (v : 𝓞 K) :
    (tuple Z hn).signal v = (n:ℝ)⁻¹ • ∑ i, (Z i).signal v := rfl

end GroupPath
end SarnakK.PrimeTransfer.MarkWave
