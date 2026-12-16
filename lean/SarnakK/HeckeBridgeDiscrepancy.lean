module

public import SarnakK.HeckeBridgeGram

/-!
# Off-diagonal Gram entries from one- and two-mark discrepancies
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

def oneMarkError (S U : Finset (𝓞 K)) (A : Test) : ℝ :=
  ‖harmonic S (fun n => orderedMass U 1 n - 1) A‖

def twoMarkError (S U V : Finset (𝓞 K)) (A : Test) : ℝ :=
  ‖harmonic S (fun n => orderedMass U 1 n * orderedMass V 1 n - 1) A‖

theorem orderedMass_conj (U : Finset (𝓞 K)) (n : 𝓞 K) :
    conj (orderedMass U 1 n) = orderedMass U 1 n := by
  rw [orderedMass_one_eq_weightedMark,weightedMark,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split <;> simp

theorem band_cross_bound (S U V : Finset (𝓞 K)) (X Y : Test) :
    let A := fun n => X n * conj (Y n)
    ‖harmonic S (fun n => conj (bandVector V Y n)) (bandVector U X)‖ ≤
      twoMarkError S U V A + oneMarkError S U A + oneMarkError S V A := by
  intro A
  let d := harmonic S (fun n => orderedMass U 1 n * orderedMass V 1 n - 1) A
  let u := harmonic S (fun n => orderedMass U 1 n - 1) A
  let v := harmonic S (fun n => orderedMass V 1 n - 1) A
  have he : harmonic S (fun n => conj (bandVector V Y n)) (bandVector U X) = d - u - v := by
    unfold d u v harmonic
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [A,bandVector,map_mul,map_sub,map_one,orderedMass_conj]
    ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le d u) le_rfl)

end SarnakK.PrimeTransfer
