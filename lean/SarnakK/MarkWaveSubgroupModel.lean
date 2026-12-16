module

public import SarnakK.MarkWaveArithmeticDown
public import SarnakK.HeckeBridgeLiftSelection

/-!
# A proper subgroup before the choice of scale

The ambient and subgroup coordinates are fixed before the denominator
and smoothness parameters are chosen. The lattice used in a candidate
may be smaller than the lattice in these coordinates.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting
open NumberField Malcev
open scoped Classical BigOperators

structure Triangular {H I : Type} [Group H] [Fintype I] (Y : H ≃ (I → ℝ)) where
  order : I ≃ Fin (Fintype.card I)
  action : ∀ x : H, ∀ i : I, ∀ t : ℝ, ∀ j, order j ≤ order i →
    Y (x * Y.symm (Pi.single i t)) j = Y x j + (Pi.single i t : I → ℝ) j

namespace Bundle.Flag

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s b : ℕ} {U : Flag e S d k s}

structure SubgroupModel (U : Flag e S d k s) (b : ℕ) where
  H : Type
  [group : Group H]
  [metric : PseudoMetricSpace H]
  [right_invariant : IsIsometricSMul Hᵐᵒᵖ H]
  T : Bundle K H B
  ι : H →* G
  isometry : ∀ a b : H, dist (ι a) (ι b) = dist a b
  inc : Inclusion T S ι
  smaller : T.rank < S.rank
  large : k ≤ b
  M : ℕ
  pos : 0 < M
  scale : M ≤ k
  contains : Contains U.space.coord S.Γ M
  V : Flag e T T.rank b s
  arithmetic : V.Arithmetic
  triangular : Triangular V.space.coord
  graded_ι : ∀ i, ∃ p, PolySize s b p ∧ ∀ x,
    U.space.coord (ι x) i = p.eval₂ (algebraMap ℚ ℝ) (V.space.coord x)
  projection_ι : ∀ i : V.I, ∃ p, PolySize s b p ∧ ∀ x,
    (V.coord x).1 i = p.eval₂ (algebraMap ℚ ℝ) (U.coord (ι x)).1

attribute [instance] SubgroupModel.group SubgroupModel.metric SubgroupModel.right_invariant

namespace SubgroupModel

variable (y : SubgroupModel U b)

def index (q : ℕ) := latticeStep y.M b.factorial s q

def bundle (q : ℕ) : Bundle K y.H B :=
  { y.T with Γ := scaledLattice y.V.space.coord (y.index q), base := 1 }

def candidate (q L : ℕ) : Alternative S where
  H := y.H
  T := y.bundle q
  ι := y.ι
  inc := ⟨y.inc.projection,y.inc.paths⟩
  smaller := y.smaller
  I := U.space.I
  J := y.V.space.I
  X := U.space.coord
  Y := y.V.space.coord
  M := y.M
  D := b.factorial
  degree := s
  q := q
  L := L
  pos := y.pos
  contains := y.contains
  lattice := rfl

theorem index_pos {q : ℕ} (hq : 0 < q) : 0 < y.index q :=
  latticeStep_pos y.pos (Nat.factorial_pos _) hq

theorem inclusion : MapBound b.factorial s y.V.space.coord U.space.coord y.ι := by
  intro i
  obtain ⟨p,hp,he⟩ := y.graded_ι i
  exact ⟨_,⟨p,hp.common,fun _ => rfl⟩,he⟩

include y in
theorem laws (h : U.Arithmetic) : Laws b.factorial s U.space.coord :=
  (h.law.mono le_rfl y.large).laws

theorem grades (q L : ℕ) : HasGrades e (y.candidate q L).T.paths := y.V.grades

end SubgroupModel
end Bundle.Flag
end SarnakK.PrimeTransfer.MarkWave.Lifting
