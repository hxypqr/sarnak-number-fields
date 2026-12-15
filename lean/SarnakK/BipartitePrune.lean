module

public import SarnakK.RobustSet

/-!
# Bipartite pruning of the robust set

Treat the two copies of the vertex set separately, even when their
underlying sets overlap. Maximizing the retained edge mass with a
penalty on each vertex gives both minimum degrees at once. The cost
below counts only edges directed from the left to the right.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type}

def biMass (m : ℝ) (T : V → V → ℝ) (U W : Finset V) : ℝ :=
  m * ∑ x ∈ U, m * ∑ y ∈ W, T x y

theorem biMass_symm (m : ℝ) {T : V → V → ℝ} (hs : ∀ x y, T x y = T y x)
    (U W : Finset V) : biMass m T U W = biMass m T W U := by
  simp only [biMass, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [hs x y]

/-- Removing one left vertex saves exactly its vertex penalty. -/
theorem biMass_erase_degree {m t : ℝ} (hm : 0 < m) (T : V → V → ℝ)
    (U W : Finset V) {x : V} (hx : x ∈ U)
    (h : biMass m T (U.erase x) W - t * (mass m (U.erase x) + mass m W) ≤
      biMass m T U W - t * (mass m U + mass m W)) :
    t ≤ m * ∑ y ∈ W, T x y := by
  have hc : (U.card : ℝ) = ((U.erase x).card : ℝ) + 1 := by
    exact_mod_cast (Finset.card_erase_add_one hx).symm
  unfold biMass mass at h
  rw [← Finset.add_sum_erase U (fun z => m * ∑ y ∈ W, T z y) hx, hc] at h
  apply le_of_mul_le_mul_left _ hm
  linarith only [h]

/-- Prune any rectangle, retaining the full saving from the masses
of the surviving vertices on both sides. -/
theorem prune_rectangle {m : ℝ} (hm : 0 < m) (t : ℝ) (T : V → V → ℝ)
    (hs : ∀ x y, T x y = T y x) (A B : Finset V) :
    ∃ U ⊆ A, ∃ W ⊆ B,
      biMass m T A B - t * (mass m A + mass m B) ≤
        biMass m T U W - t * (mass m U + mass m W) ∧
      (∀ x ∈ U, t ≤ m * ∑ y ∈ W, T x y) ∧
      (∀ y ∈ W, t ≤ m * ∑ x ∈ U, T y x) := by
  let score (p : Finset V × Finset V) :=
    biMass m T p.1 p.2 - t * (mass m p.1 + mass m p.2)
  let pairs := A.powerset ×ˢ B.powerset
  have mem (U W : Finset V) : (U,W) ∈ pairs ↔ U ⊆ A ∧ W ⊆ B := by
    simp only [pairs, Finset.mem_product, Finset.mem_powerset]
  have hAB : (A,B) ∈ pairs := (mem A B).mpr ⟨fun _ h => h, fun _ h => h⟩
  obtain ⟨⟨U,W⟩,hp,hmax⟩ := Finset.exists_max_image pairs score ⟨(A,B),hAB⟩
  obtain ⟨hU,hW⟩ := (mem U W).mp hp
  refine ⟨U,hU,W,hW,hmax (A,B) hAB,?_,?_⟩
  · intro x hx
    exact biMass_erase_degree hm T U W hx (hmax (U.erase x,W)
      ((mem _ _).mpr ⟨(Finset.erase_subset x U).trans hU,hW⟩))
  · intro y hy
    apply biMass_erase_degree hm T W U hy
    rw [biMass_symm m hs (W.erase y) U, biMass_symm m hs W U,
      add_comm (mass m (W.erase y)), add_comm (mass m W)]
    exact hmax (U,W.erase y) ((mem _ _).mpr ⟨hU,(Finset.erase_subset y W).trans hW⟩)

variable [Fintype V]

theorem biMass_le {m : ℝ} (hm : 0 ≤ m) (T : V → V → ℝ)
    (hp : ∀ x y, 0 ≤ T x y) (h1 : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (U W : Finset V) : biMass m T U W ≤ mass m U := by
  calc
    _ ≤ m * ∑ _x ∈ U, (1 : ℝ) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hm
      refine le_trans ?_ (h1 x)
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ W) (fun y _ _ => hp x y)) hm
    _ = _ := by simp [mass]

/-- From the robust set A to all remaining vertices. At most 2t of
directed edge mass is lost, hence at most 4t for both orientations. -/
theorem bipartite_prune_cost {m d κ t : ℝ}
    (hm : 0 < m) (hcap : m * Fintype.card V ≤ 1)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hsmall : 3 * t ≤ d * κ)
    (T : V → V → ℝ) (hp : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x)
    (hr : ∀ x, d ≤ m * ∑ y, T x y) (h1 : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (A : Finset V) (hA : κ ≤ mass m A) :
    ∃ U ⊆ A, ∃ W : Finset V, t ≤ mass m U ∧ t ≤ mass m W ∧
      (∀ x ∈ U, t ≤ m * ∑ y ∈ W, T x y) ∧
      (∀ y ∈ W, t ≤ m * ∑ x ∈ U, T y x) ∧
      biMass m T A Finset.univ - biMass m T U W ≤ 2 * t := by
  obtain ⟨U,hU,W,_,hgain,hleft,hright⟩ := prune_rectangle hm t T hs A Finset.univ
  have htotal (S : Finset V) : mass m S ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ S)) hm.le).trans hcap
  have hcost : biMass m T A Finset.univ - biMass m T U W ≤ 2 * t := by
    have hub := mul_le_mul_of_nonneg_left (add_le_add (htotal A) (htotal Finset.univ)) ht
    have hlb : 0 ≤ t * (mass m U + mass m W) := by unfold mass; positivity
    linarith only [hgain,hub,hlb]
  have hinit : d * mass m A ≤ biMass m T A Finset.univ := by
    calc
      _ = m * ∑ _x ∈ A, d := by rw [Finset.sum_const, nsmul_eq_mul, mass]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hr x) hm.le
  have hkeep : t ≤ biMass m T U W := by
    linarith only [hcost, hinit, hsmall, mul_le_mul_of_nonneg_left hA hd]
  refine ⟨U,hU,W,hkeep.trans (biMass_le hm.le T hp h1 U W),?_,hleft,hright,hcost⟩
  rw [biMass_symm m hs U W] at hkeep
  exact hkeep.trans (biMass_le hm.le T hp h1 W U)

theorem bipartite_prune {m d κ t : ℝ}
    (hm : 0 < m) (hcap : m * Fintype.card V ≤ 1)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hsmall : 3 * t ≤ d * κ)
    (T : V → V → ℝ) (hp : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x)
    (hr : ∀ x, d ≤ m * ∑ y, T x y) (h1 : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (A : Finset V) (hA : κ ≤ mass m A) :
    ∃ U ⊆ A, ∃ W : Finset V, t ≤ mass m U ∧ t ≤ mass m W ∧
      (∀ x ∈ U, t ≤ m * ∑ y ∈ W, T x y) ∧
      (∀ y ∈ W, t ≤ m * ∑ x ∈ U, T y x) := by
  obtain ⟨U,hU,W,h₁,h₂,h₃,h₄,_⟩ :=
    bipartite_prune_cost hm hcap hd ht hsmall T hp hs hr h1 A hA
  exact ⟨U,hU,W,h₁,h₂,h₃,h₄⟩

end SarnakK.RobustSet
