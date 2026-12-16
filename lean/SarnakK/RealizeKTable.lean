module

public import SarnakK.RaisingBridgeChainSize
public import SarnakK.RaisingBridgeChainSample
public import SarnakK.MarkWavePulledLaws

/-!
# Ordered polynomial multiplication tables

Start with a graded law in adapted coordinates.  Integer points are
only required to be closed under multiplication.  The triangular
shift chart uses polynomial interpolation of powers, but we retain
the original weights rather than the exponential chain weights.
This distinction keeps the order independent of the dimension.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse
open Malcev PrimeTransfer PrimeTransfer.MarkWave MvPolynomial
open scoped Classical

def HeightAt {I : Type} (D : ℕ) (P : MvPolynomial I ℚ) : Prop :=
  ∀ a, (P.coeff a).num.natAbs ≤ D ∧ (P.coeff a).den ≤ D

structure Table (r s D : ℕ) where
  G : Type
  [group : Group G]
  law : GradedGroup G r
  zero : law.coord 1 = 0
  sorted : Monotone law.weight
  closed : ChainLaw.Closed law.coord
  positive : 0 < s
  bound : ∀ i, law.weight i ≤ s
  product : ∀ i, HeightAt D (law.mulPoly i)
  inverse : ∀ i, HeightAt D (law.invPoly i)

attribute [instance] Table.group

namespace Table

variable {r s D : ℕ} (T : Table r s D)

theorem mul_pos (j) : 0 < Sum.elim T.law.weight T.law.weight j := by
  cases j <;> exact T.law.positive _

theorem mul_bound (i) : PolySize s D (T.law.mulPoly i) :=
  ⟨(ordinary_le_weighted T.mul_pos _).trans ((T.law.mulDegree i).trans (T.bound i)),
    fun a => (T.product i a).1,fun a => (T.product i a).2⟩

theorem inv_bound (i) : PolySize s D (T.law.invPoly i) :=
  ⟨(ordinary_le_weighted T.law.positive _).trans ((T.law.invDegree i).trans (T.bound i)),
    fun a => (T.inverse i a).1,fun a => (T.inverse i a).2⟩

/-- Splitting the graded multiplication polynomial when one input
has no earlier coordinates gives the triangular addition rule. -/
theorem chain : ChainLaw T.law.coord := by
  refine ⟨T.zero,?_⟩
  intro x y i h
  let a := Sum.elim (T.law.coord x) (T.law.coord 1)
  let b := Sum.elim (T.law.coord 1) (T.law.coord y)
  let f := (T.law.mulPoly i).eval₂ (algebraMap ℚ ℝ)
  have hab : a+b = Sum.elim (T.law.coord x) (T.law.coord y) := by
    funext j
    cases j <;> simp [a,b,T.zero]
  have hz : Sum.elim (T.law.coord 1) (T.law.coord 1) = (0 : Fin r ⊕ Fin r → ℝ) := by
    funext j
    cases j <;> simp [T.zero]
  have he : f (a+b) + f 0 = f a + f b := by
    rcases h with hx|hy
    · rw [add_comm a b,add_comm (f a)]
      apply eval_split T.mul_pos (T.law.mulDegree i)
      rintro (j|j) hj
      · exact ⟨T.sorted (le_of_not_gt fun h' => hj (hx j h')),congrFun T.zero j⟩
      exact (hj (congrFun T.zero j)).elim
    apply eval_split T.mul_pos (T.law.mulDegree i)
    rintro (j|j) hj
    · exact (hj (congrFun T.zero j)).elim
    exact ⟨T.sorted (le_of_not_gt fun h' => hj (hy j h')),congrFun T.zero j⟩
  rw [hab,← hz] at he
  unfold f a b at he
  rw [← T.law.mulLaw,← T.law.mulLaw,← T.law.mulLaw,← T.law.mulLaw,
    one_mul,mul_one,one_mul,T.zero,Pi.zero_apply,add_zero] at he
  exact he

def system : ChainGroup T.G r s D where
  coord := T.law.coord
  chain := T.chain
  positive := T.positive
  mul := T.law.mulPoly
  inv := T.law.invPoly
  mulBound := T.mul_bound
  invBound := T.inv_bound
  product := T.law.mulLaw
  inverse := T.law.invLaw

theorem integral : T.system.Integral :=
  ⟨T.closed,fun _ hx => T.closed.inverse T.chain hx⟩

def pres : Presentation := T.system.presentation D (Nat.cast_nonneg _)

def realize : Realization T.pres where
  G := T.G
  group := inferInstance
  law := T.law
  gen := T.system.gen
  shift := (T.system.realization D (Nat.cast_nonneg _)).shift

theorem model : IntegralModel T.realize := by
  have h := T.system.model T.integral D (Nat.cast_nonneg _)
  exact ⟨⟨h.exactAction.diff,h.exactAction.power⟩,T.sorted,h.gen,h.integral⟩

theorem size {u : ℕ} (hd : D ≤ u) (hc : D * lawCost r s D ^ (s+1) ≤ u) :
    NilSize T.realize s u := by
  have h := T.model
  refine ⟨h.exactAction,h.sorted,h.gen,h.integral,T.bound,
    fun i => (T.mul_bound i).mono le_rfl hd,fun i => (T.inv_bound i).mono le_rfl hd,
    Nat.cast_le.mpr hd,?_⟩
  intro x y hx hy
  refine (mul_le_mul_of_nonneg_left (T.system.chart_lip x y hx hy) (Nat.cast_nonneg D)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact_mod_cast hc

end Table
end SarnakK.Hecke.CoordinateInverse
