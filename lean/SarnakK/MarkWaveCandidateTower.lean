module

public import SarnakK.MarkWaveCandidateCost

/-!
# One tower bound for all rescaled subgroup candidates

Maximizing over the finite parameter box avoids imposing any
monotonicity in the degree or in the subgroup data.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle
open NumberField Malcev Hecke
open scoped Classical BigOperators

theorem candidate_tower {u s : ℕ → ℕ} (hu : TowerBound u) (hs : TowerBound s) :
    ∃ v : ℕ → ℕ, TowerBound v ∧ ∀ n, ∀ M b k q L : ℕ,
      M ≤ u n → b ≤ u n → k ≤ u n → q ≤ u n → L ≤ u n →
      (childBudget M b (s n) k q L + 1)^2 ≤ v n ∧ inversePeriod M b.factorial (s n) q ≤ v n := by
  let I (n : ℕ) := Fin 5 → Fin (u n+1)
  let cost (n) (i : I n) : ℕ :=
    max ((childBudget (i 0) (i 1) (s n) (i 2) (i 3) (i 4) + 1)^2)
      (inversePeriod (i 0) (i 1).val.factorial (s n) (i 3))
  have h (n) : ∃ i : I n, ∀ j, cost n j ≤ cost n i := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (cost n) Finset.univ_nonempty
    exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩
  choose i hi using h
  have hb (j : Fin 5) : TowerBound (fun n => (i n j).val) :=
    hu.mono (fun n => Nat.le_of_lt_succ (i n j).isLt)
  have hc := childBudget_tower (hb 0) (hb 1) hs (hb 2) (hb 3) (hb 4)
  have hp := inversePeriod_tower (hb 0) (factorial_bound (hb 1)) hs (hb 3)
  refine ⟨fun n => cost n (i n),((hc.add (TowerBound.const 1)).pow 2).maximum hp,?_⟩
  intro n M b k q L hM hb hk hq hL
  let j : I n := ![⟨M,Nat.lt_succ_of_le hM⟩,⟨b,Nat.lt_succ_of_le hb⟩,⟨k,Nat.lt_succ_of_le hk⟩,⟨q,Nat.lt_succ_of_le hq⟩,⟨L,Nat.lt_succ_of_le hL⟩]
  exact max_le_iff.mp (hi n j)

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle
