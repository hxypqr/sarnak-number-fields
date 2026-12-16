module

public import SarnakK.LawEntropyPrimeSlots
public import SarnakK.LawEntropyScale

/-!
# The sequence of disjoint dyadic prime ranges

For each physical slot, multiply its starting exponent by the exact
number of dyadic blocks needed for the quota. A further factor of 16
separates the next slot from every earlier norm. The stage and slot
numbers below are zero based.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw.EntropyGrid
open NumberField Hecke Seed CellLaw EntropyScale
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L} {u : ℝ}

structure Chain (P : Source A) (_G : Mesh K C L) (u : ℝ) where
  first : ℕ
  one : 1 ≤ u
  log : 1 ≤ Real.log u
  fine : 2 ≤ L
  large : P.N ≤ first
  five : 5 ≤ first
  enough : 8 * bins K C L ≤ P.c * first
  sparse : ∀ i, 2 * (P.c+2) * quota u i ≤ first

namespace Chain
variable (B : Chain P G u)

def start : ℕ → ℕ
  | 0 => B.first
  | i+1 => 16 * (2 ^ ⌈4 * quota u i / P.c⌉₊ * start i)

theorem growth (i : ℕ) : 16 * B.start i ≤ B.start (i+1) := by
  rw [start]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))

theorem base_le (i : ℕ) : B.first ≤ B.start i := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans (B.growth i))

theorem start_pos (i : ℕ) : 0 < B.start i :=
  (by decide : 0 < 5).trans_le (B.five.trans (B.base_le i))

theorem strict : StrictMono B.start := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact (by have := B.start_pos i; omega : B.start i < 16 * B.start i).trans_le (B.growth i)

def slot (i : ℕ) : Range P G where
  v := quota u i
  pos := quota_pos B.one B.log i
  start := B.start i
  large := B.large.trans (B.base_le i)
  five := B.five.trans (B.base_le i)
  enough := B.enough.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (B.base_le i)) P.pos.le)
  sparse := (B.sparse i).trans (Nat.cast_le.mpr (B.base_le i))
  fine := B.fine

theorem start_next (i : ℕ) : B.start (i+1) = 16 * (B.slot i).stop := rfl

theorem gap {i j : ℕ} (h : i < j) : 16 * (B.slot i).stop ≤ B.start j :=
  B.strict.monotone (show i+1 ≤ j from h)

theorem disjoint : Pairwise (fun i j => Disjoint (B.slot i).bands (B.slot j).bands) := by
  have hl (i j : ℕ) (h : i < j) : Disjoint (B.slot i).bands (B.slot j).bands := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    have hl : B.start j ≤ k := (Finset.mem_Ico.mp hk').1
    have hu := (Finset.mem_Ico.mp hk).2
    have hg := B.gap h
    omega
  exact fun i j h => (lt_or_gt_of_ne h).elim (hl i j) (fun h' => (hl j i h').symm)

def level (j : ℕ) (s : Fin (width u)) := B.slot (j * width u + s)

abbrev layer (j : ℕ) := slots (B.level j)

theorem layer_size (j : ℕ) : Fintype.card (B.layer j).S = width u := Fintype.card_fin _

theorem layer_pairwise (j : ℕ) :
    Pairwise (fun l r => IsCoprime ((B.layer j).ideals l) ((B.layer j).ideals r)) := by
  refine slots_pairwise _ fun s t h => B.disjoint ?_
  exact fun he => h (Fin.ext (Nat.add_left_cancel he))

theorem layer_quota (j : ℕ) (s : Fin (width u)) : (B.layer j).v s =
    if j < early u then (Real.log u)^10 else (slotCount u : ℝ)^6 := by
  change quota u (j * width u + s) = _
  have h : j * width u + s.val < prefixSize u ↔ j < early u := by
    change _ < early u * width u ↔ _
    constructor
    · intro he
      by_contra! hn
      exact (not_lt_of_ge ((Nat.mul_le_mul_right (width u) hn).trans
        (Nat.le_add_right _ _))) he
    · intro he
      refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ (show j+1 ≤ early u from he))
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left s.isLt _
  simp only [quota,h]

def price (j : ℕ) := ∏ s, (B.level j s).cost

theorem price_bound (j : ℕ) (b : (B.layer j).Tuple) :
    (B.layer j).penalty b ≤ B.price j := slots_penalty (B.level j) b

end Chain
end SarnakK.OrdinaryLaw.EntropyGrid
