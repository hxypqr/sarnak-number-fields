module

public import SarnakK.SignBridgeLineBudgets

/-!
# One cutoff meeting all integer-direction size constraints
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

theorem cutoff {R J : ℕ → ℕ} (hR : TowerBound R) (hJ : TowerBound J)
    (hj : ∀ n, 0 < J n) (d l C i₀ : ℕ) {T : ℕ → ℕ} (hT : TowerBound T) :
    ∃ z : ℕ → ℕ, TowerBound z ∧ (∀ n, 0 < z n) ∧ ∀ n i : ℕ, z n ≤ i →
      J n ≤ z n ∧ 1 ≤ i ∧ i₀ ≤ i ∧ T n ≤ i ∧ 2*C ≤ i ∧
      (2*(20*d*(J n^l)+1))^2 ≤ i ∧ R n*((J n^l+1)*(J n^l).factorial) ≤ i := by
  let B n := J n ^ l
  have hb : TowerBound B := hJ.pow l
  let v n := (2*(20*d*B n+1))^2
  let w n := R n*((B n+1)*(B n).factorial)
  have hv : TowerBound v := ((TowerBound.const 2).mul
    (((TowerBound.const (20*d)).mul hb).add (.const 1))).pow 2
  have hw : TowerBound w := hR.mul ((hb.add (.const 1)).mul (factorial_tower hb))
  let z n := max (J n) (max i₀ (max (T n) (max (2*C) (max (v n) (w n)))))
  have hz : TowerBound z := hJ.maximum ((TowerBound.const i₀).maximum
    (hT.maximum ((TowerBound.const (2*C)).maximum (hv.maximum hw))))
  refine ⟨z,hz,fun n => (hj n).trans_le (le_max_left _ _),?_⟩
  intro n i hi
  have hp : J n ≤ z n := le_max_left _ _
  refine ⟨hp,(hj n).trans_le (hp.trans hi),?_⟩
  simpa only [max_le_iff,v,w,B] using (max_le_iff.mp hi).2

end SarnakK.PrimeTransfer.MarkWave.Short
