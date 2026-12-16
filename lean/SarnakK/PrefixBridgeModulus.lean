module

public import SarnakK.LawEntropyBatch
public import SarnakK.LawEntropyGeometry

/-!
# Composite row moduli and nominal cell sizes

The lower bound holds for every choice of generators. The upper
bound uses the width of the chosen cells and the one-sided loss
from passing to the integer radius of the prime supply.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] (S : EntropySlots K)
local notation "dK" => Module.finrank ℚ K

theorem EntropySlots.prefix_width (b : S.Tuple) (u : S.S → ℝ)
    (hc : ∀ s i, (Ideal.absNorm (S.p s (b s) i) : ℝ) ≤ u s * S.x s (b s))
    (h : (∏ s, u s) ≤ 3/2) (d : ∀ s, S.I s (b s)) :
    (∏ s, (Ideal.absNorm (S.p s (b s) (d s)) : ℝ)) ≤ 3/2 * S.spanSize b := by
  calc
    _ ≤ ∏ s, u s * S.x s (b s) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun _ _ => hc _ _)
    _ = (∏ s, u s) * S.spanSize b := Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul_of_nonneg_right h (S.spanSize_pos b).le

theorem EntropySlots.prefix_rowModulus
    (hp : Pairwise (fun i j => IsCoprime (S.ideals i) (S.ideals j)))
    (b : S.Tuple) (N : ℕ)
    (hround : (N : ℝ)^dK ≤ S.spanSize b ∧ S.spanSize b ≤ 4/3 * (N : ℝ)^dK)
    (hupper : ∀ d : ∀ s, S.I s (b s),
      (∏ s, (Ideal.absNorm (S.p s (b s) (d s)) : ℝ)) ≤ 3/2 * S.spanSize b) :
    ∀ d, (Ideal.absNorm (rowModulus (chosenIdeals S.ideals b) d) : ℝ) ∈
      Set.Icc ((N : ℝ)^dK / 2) (2 * (N : ℝ)^dK) := by
  intro d
  rw [rowModulus_product _ (chosenIdeals_coprime S.ideals hp b),map_prod,Nat.cast_prod]
  constructor
  · refine (half_le_self (show 0 ≤ (N : ℝ)^dK by positivity)).trans
      (hround.1.trans (Finset.prod_le_prod₀ (fun s _ => (S.norm_pos s _).le) ?_))
    intro s _
    change _ ≤ (Ideal.absNorm (S.p s (b s) (d s)) : ℝ)
    rw [← ideal_quotient_card]
    exact S.lower _ _ _
  · exact (hupper d).trans (by linarith only [hround.2])

end SarnakK.OrdinaryLaw
