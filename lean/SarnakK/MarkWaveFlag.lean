module

public import SarnakK.MarkWaveCentralQuotient
public import SarnakK.MarkWaveTracks

/-!
# An ordered flag in the projection kernel

Each coordinate direction is central modulo the higher directions.
The base coordinates distinguish the fibres even if the projection
is not onto. The flag orders the central quotients used in descent.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle
open NumberField Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s : ℕ}

structure Flag (e : Coordinates K) (S : Bundle K G B) (d k s : ℕ) where
  I : Type
  [finite : Fintype I]
  rank : S.rank = d
  dim : Fintype.card I + d ≤ k
  coord : G ≃ ((I → ℝ) × Space d)
  zero : (coord 1).2 = 0
  projection : ∀ x y, S.φ x = S.φ y ↔ (coord x).1 = (coord y).1
  baseWeight : I → ℕ
  weight : Fin d → ℕ
  base_bound : ∀ i, baseWeight i ≤ s
  bound : ∀ i, weight i ≤ s
  graded : ∀ f, f ∈ S.paths ↔
    (∀ i, (Terms.monomials e (baseWeight i)).Spans (fun v => (coord (f v)).1 i)) ∧
    (∀ i, (Terms.monomials e (weight i)).Spans (fun v => (coord (f v)).2 i))
  z : Fin d → ℝ → G
  entry : ∀ i t, coord (z i t) = ((coord 1).1,Pi.single i t)
  integral : ∀ i (m : ℤ), z i m ∈ S.Γ
  speed : ∀ i t, dist 1 (z i t) ≤ k * |t|
  action : ∀ x i t, (coord (x*z i t)).1 = (coord x).1 ∧ (coord (z i t*x)).1 = (coord x).1 ∧
    ∀ j, j ≤ i → (coord (x*z i t)).2 j = (coord x).2 j + (Pi.single i t : Space d) j ∧
      (coord (z i t*x)).2 j = (coord x).2 j + (Pi.single i t : Space d) j

attribute [instance] Flag.finite

namespace Flag

variable (F : Flag e S d k s)

def space : PolynomialSpace e where
  G := G
  I := F.I ⊕ Fin d
  coord := F.coord.trans (Equiv.sumArrowEquivProdArrow F.I (Fin d) ℝ).symm
  degree := Sum.elim F.baseWeight F.weight
  lattice := S.Γ
  paths := S.paths
  graded f := by
    rw [F.graded]
    constructor
    · rintro ⟨hx,hy⟩ (i|j)
      · exact hx i
      exact hy j
    intro h
    exact ⟨fun i => h (.inl i),fun j => h (.inr j)⟩

include F in
theorem grades : HasGrades e S.paths := F.space.hasGrades

include F in
theorem constant (x : G) : (fun _ => x) ∈ S.paths := F.space.constant x

include F in
theorem injective (hd : d = 0) : Function.Injective S.φ := by
  subst d
  intro x y h
  exact F.coord.injective (Prod.ext ((F.projection _ _).mp h) (Subsingleton.elim _ _))

variable (U : Flag e S (d+1) k s)

def line : CentralLine S.Γ where
  z := U.z (Fin.last d)
  zero := by
    apply U.coord.injective
    rw [U.entry,Pi.single_zero,← U.zero]
  add t v := by
    apply U.coord.injective
    obtain ⟨hx,_,hy⟩ := U.action (U.z (Fin.last d) t) (Fin.last d) v
    refine Prod.ext ?_ (funext fun j => ?_)
    · rw [hx,U.entry,U.entry]
    rw [(hy j (Fin.le_last j)).1,U.entry,U.entry,Pi.single_add]
    rfl
  central t x := by
    apply U.coord.injective
    obtain ⟨ha,hb,hc⟩ := U.action x (Fin.last d) t
    exact Prod.ext (hb.trans ha.symm) (funext fun j =>
      (hc j (Fin.le_last j)).2.trans (hc j (Fin.le_last j)).1.symm)
  integral := U.integral _

theorem kernel (t : ℝ) : S.φ (U.line.z t) = 1 := by
  rw [← map_one S.φ,U.projection]
  change (U.coord (U.z _ t)).1 = _
  rw [U.entry]

theorem length : U.line.Length k := U.speed _

def down := S.reduce U.line U.kernel

theorem quotient : QuotientData S U.down U.line.quotientMap :=
  S.reduce_data _ _ (by rw [U.rank]; exact Nat.succ_pos _) (fun _ => U.constant _)

end Flag
end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle
