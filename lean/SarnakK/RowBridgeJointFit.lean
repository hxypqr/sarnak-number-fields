module

public import SarnakK.RowBridgeRecord

/-!
# One residue table for all possible anchor and lower words
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {B V X D I J : Type} [Fintype B] [Fintype V] [Fintype X] [Nonempty X]
    [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]

def comparisonCost (U T A O : ℝ) : ℝ := 256 * (U + T) + 8 * (2 * A + O)

def wordCost (upper comp tail top rest : ℝ) : ℝ :=
  2048 * (comp + upper) + 256 * tail + 128 * top + 8 * rest

omit [Nonempty D] [Nonempty X] in
theorem mean_move {Y : Type} [Fintype Y] (f : D → B → X → Y → ℝ) :
    (𝔼 a, 𝔼 x, 𝔼 y, 𝔼 d, f d a x y) = 𝔼 d, 𝔼 a, 𝔼 x, 𝔼 y, f d a x y := by
  rw [Finset.expect_comm (s := (Finset.univ : Finset D))]
  refine Finset.expect_congr rfl fun a _ => ?_
  rw [Finset.expect_comm (s := (Finset.univ : Finset D))]
  exact Finset.expect_congr rfl fun x _ => by rw [Finset.expect_comm]

variable (r : ∀ i, V → Z i) (W : B → V → ℝ) (g : X → V → D → ℝ)
    (u : B → X → D → V → ℝ) (C : D → J → V → ℝ) (P : I → J → V → ℝ)

/-- The table is fixed before the word choices. Its expectation uses
only the product of uniform residue laws. -/
def HasFittingTable (δ : ℝ) : Prop :=
  ∃ h : B → X → (∀ i, Z i) → ℝ, (𝔼 a, 𝔼 x, 𝔼 z, h a x z) ≤ δ ∧
    ∀ a x z (A Y : V → ℝ) (c : D → J) (p : I → J),
      let k := markVector (residueHit r) z
      let F := actualRows r (W a) (g x) (u a x) A C (fun i _ => P i) z
      fitBill (W a) k F Y ≤
        wordCost (𝔼 d, loss (u a x d) A Y) (𝔼 d, loss (u a x d) (C d (c d)) Y)
          (𝔼 d, loss (withMean (onRow (W a) (g x) d) k) (C d (c d)) Y)
          (𝔼 i, loss (withMean (onRow (W a) k i) (g x)) (P i (p i)) Y)
          (𝔼 i, loss (primeTest (W a) k i) (P i (p i)) Y) + h a x z

set_option maxHeartbeats 1600000 in
theorem fit_concentration (hW : ∀ a v, 0 ≤ W a v)
    (hg : ∀ x v d, 0 ≤ g x v d) (hu : ∀ a x d v, 0 ≤ u a x d v)
    (U T : D → ℝ) (A O : I → ℝ)
    (hU : ∀ d, ∃ h : B → X → ℝ, (𝔼 a, 𝔼 x, h a x) ≤ U d ∧
      ∀ a x j l, loss (onRow (W a) (g x) d) (C d j) (C d l) ≤
        loss (u a x d) (C d j) (C d l) + h a x)
    (hT : ∀ d, ∃ h : B → X → (∀ i, Z i) → ℝ, (𝔼 a, 𝔼 x, 𝔼 z, h a x z) ≤ T d ∧
      ∀ a x z j l, loss (withMean (onRow (W a) (g x) d) (markVector (residueHit r) z))
        (C d j) (C d l) ≤ loss (onRow (W a) (g x) d) (C d j) (C d l) + h a x z)
    (hA : ∀ i, ∃ h : B → X → (∀ i, Z i) → ℝ, (𝔼 a, 𝔼 x, 𝔼 z, h a x z) ≤ A i ∧
      ∀ a x z j l, let w := onRow (W a) (markVector (residueHit r) z) i
                   loss w (P i j) (P i l) ≤ loss (withMean w (g x)) (P i j) (P i l) + h a x z)
    (hO : ∀ i, ∃ h : B → (∀ i, Z i) → ℝ, (𝔼 a, 𝔼 z, h a z) ≤ O i ∧
      ∀ a z j l, let k := markVector (residueHit r) z
                 let w := onRow (W a) k i
                 loss (fun v => w v * others (k v) i) (P i j) (P i l) ≤
                   loss w (P i j) (P i l) + h a z) :
    HasFittingTable r W g u C P
      (comparisonCost (𝔼 d, U d) (𝔼 d, T d) (𝔼 i, A i) (𝔼 i, O i)) := by
  choose f hf using hU
  choose t ht using hT
  choose m hm using hA
  choose o ho using hO
  refine ⟨fun a x z => comparisonCost (𝔼 d, f d a x) (𝔼 d, t d a x z)
    (𝔼 i, m i a x z) (𝔼 i, o i a z),?_,?_⟩
  · have hf' : (𝔼 a, 𝔼 x, 𝔼 _z : (∀ i, Z i), 𝔼 d, f d a x) ≤ 𝔼 d, U d := by
      rw [mean_move (fun d a x (_ : ∀ i, Z i) => f d a x)]
      simp only [Fintype.expect_const]
      exact Finset.expect_le_expect fun d _ => (hf d).1
    have ho' : (𝔼 a, 𝔼 _x : X, 𝔼 z, 𝔼 i, o i a z) ≤ 𝔼 i, O i := by
      rw [mean_move (fun i a (_ : X) z => o i a z)]
      simp only [Fintype.expect_const]
      exact Finset.expect_le_expect fun i _ => (ho i).1
    simp only [comparisonCost,Finset.expect_add_distrib,← Finset.mul_expect]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hf' ((mean_move t).trans_le
        (Finset.expect_le_expect fun d _ => (ht d).1))) (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
        ((mean_move m).trans_le (Finset.expect_le_expect fun i _ => (hm i).1))
        (by norm_num)) ho') (by norm_num))
  · intro a x z w Y c p
    have hh := fit_record r (W a) (g x) (u a x) w Y C (fun i _ => P i) z c p
      (fun d => f d a x) (fun d => t d a x z) (fun i => m i a x z) (fun i => o i a z)
      (hW a) (hg x) (hu a x) (fun d => (hf d).2 a x) (fun d => (ht d).2 a x z)
      (fun i => (hm i).2 a x z) (fun i => (ho i).2 a z)
    exact hh.trans_eq (by dsimp only [fittingCost,wordCost,comparisonCost]; ring)

end SarnakK.RecordFit
