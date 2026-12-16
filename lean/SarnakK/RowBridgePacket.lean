module

public import SarnakK.RowBridgeResidues

/-!
# Constructing one entropy packet with no assumed public residue charge
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : EntropyState e R U}
    {M g D T η : ℝ} (S : EntropySlots K)

set_option maxHeartbeats 1500000 in
def EntropySlots.packet
    (old : ∀ l, IsCoprime A.q (S.ideals l))
    (pair : Pairwise (fun l r => IsCoprime (S.ideals l) (S.ideals r)))
    (prime : ∀ i, (S.ideals i).IsPrime) (hx : ∀ s j, 1 ≤ S.x s j)
    (small : ∑ s, (S.v s)⁻¹ ≤ 1/12) (hη : 0 ≤ η)
    (geo : ∀ j, RowExtension A (chosenIdeals S.ideals j) η)
    (hD : 1 ≤ D)
    (hsize : ∀ j, Fintype.card A.V * S.spanSize j ≤ D * Fintype.card (geo j).target.V)
    (hpen : ∀ j, S.penalty j ≤ T) (hprice : 8 * D * T ≤ Real.exp (g/10))
    (hM : 0 ≤ M) (hrate : residueFactor K * M * Real.exp (3*g/2) ≤ Fintype.card A.V)
    (hq : ∀ j, 1 + Real.log (2 * (Ideal.absNorm A.q : ℝ)) ≤ S.spanSize j) :
    EntropyPacket A S M g D T η where
  old := old
  pairwise := pair
  small := small
  factor_nonneg := hη
  geometry := geo
  distortion := hD
  size := hsize
  penalty := hpen
  price := hprice
  residues j := residue_growth hM hD ((S.penalty_one j).trans (hpen j))
    (residueFactor_pos (K := K)).le (S.spanSize_pos j).le hprice hrate (hsize j)
    (S.publicCost_bound j pair prime (fun s => hx s (j s)) (hq j))

end SarnakK.OrdinaryLaw
