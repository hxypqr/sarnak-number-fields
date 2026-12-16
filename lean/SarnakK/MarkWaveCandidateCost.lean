module

public import SarnakK.MarkWaveScaledSection

/-!
# Explicit costs for rebasing a proper subgroup candidate

The bounds are independent of the new base path. In particular the
denominator parameter is chosen before inflating the child budget.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle
open NumberField Malcev Hecke
open scoped Classical BigOperators

def childBudget (M b s k q L : ℕ) : ℕ :=
  let t := latticeStep M b.factorial s q
  subgroupCost M b.factorial s q k L + b*t + dilationCost s b t + shiftCost b s t*t

theorem childBudget_tower {M b s k q L : ℕ → ℕ} (hM : TowerBound M) (hb : TowerBound b)
    (hs : TowerBound s) (hk : TowerBound k) (hq : TowerBound q) (hL : TowerBound L) :
    TowerBound (fun n => childBudget (M n) (b n) (s n) (k n) (q n) (L n)) := by
  have hf := factorial_bound hb
  have ht := latticeStep_tower hM hf hs hq
  exact (((subgroupCost_tower hM hf hs hq hk hL).add (hb.mul ht)).add
    (dilation_tower hs hb ht)).add ((shiftCost_tower hb hs ht).mul ht)

namespace Flag.SubgroupModel

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s b q L n v w : ℕ} {U : Flag e S d k s}
    (y : SubgroupModel U b)

def version (q L : ℕ) := (childBudget y.M b s k q L+1)^2

theorem bounded (hq : 0 < q) (hv : y.version q L ≤ v) (hw : (y.candidate q L).modulus ≤ w)
    {g : 𝓞 K → B} (hg : g ∈ y.T.image) :
    ((y.candidate q L).rebase g).Bounded (Tag.family (RationalFlag e s)) n k v w := by
  let t := y.index q
  let j := childBudget y.M b s k q L
  have he : j = (y.candidate q L).cost k + b*t + dilationCost s b t + shiftCost b s t*t := rfl
  have hd : b.factorial ∣ t := divides_step _ _ _ _
  refine ⟨hw,j,?_,?_,hv⟩
  · change (y.candidate q L).cost k ≤ j
    omega
  exact y.arithmetic.data_scaled y.triangular (y.index_pos hq) hd
    (show b*t ≤ j by omega) (show dilationCost s b t ≤ j by omega)
    (show shiftCost b s t*t ≤ j by omega) hg n

end Flag.SubgroupModel
end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle
