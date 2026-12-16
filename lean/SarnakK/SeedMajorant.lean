module

public import SarnakK.SeedTruncation
public import SarnakK.SeedIntegrable

/-!
# Summing the initial error over all sites and divisors

The comparison function is nonnegative on all pairs. It bounds the
squared error on retained pairs and is at least one on discarded pairs.
All upper bounds use the original normalization.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Sampling
open scoped Classical

variable {K : Type} [DecidableEq K] [Field K] {J V : Finset K}

omit [Field K] in
theorem loss_majorant_row {D A P : Finset K} (hD : D ⊆ A) (hp : A ⊆ P)
    (g b : K → ℝ) (hg : ∀ d ∈ D, g d ≤ b d)
    (hd : ∀ d ∈ A, d ∉ D → 1 ≤ b d) (hb : ∀ d ∈ P, 0 ≤ b d) :
    (∑ d ∈ D, g d) + (A \ D).card ≤ ∑ d ∈ P, b d := by
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hp (fun d h _ => hb d h))
  rw [← Finset.sum_sdiff hD,add_comm]
  refine add_le_add ?_ (Finset.sum_le_sum hg)
  simpa using (Finset.sum_le_sum (s := A \ D) (f := fun _ => (1:ℝ))
    (g := b) fun d h => hd d (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp h).2)

set_option maxHeartbeats 600000 in
theorem Record.loss_majorant (r : Record J V) (f : K → Bool) (F : K → ℝ)
    (A : K → Finset K) {I P : Finset K} (hI : r.active ⊆ I)
    (hA : ∀ i ∈ r.active, (A i).Nonempty) (hp : ∀ i ∈ r.active, A i ⊆ P)
    (hD : ∀ i ∈ r.active, r.D i ⊆ A i) (hw : ∀ i ∈ r.active, r.w i = (A i).card)
    (hx : ∀ i ∈ r.active, |F i| ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (hρ : ∀ i ∈ r.active, r.ρ i ≤ c * r.w i)
    (b : K → K → ℝ) (hb : ∀ i ∈ I, ∀ d ∈ P, 0 ≤ b i d)
    (hg : ∀ i ∈ r.active, ∀ d ∈ r.D i, (F i - r.a i d f)^2 ≤ b i d)
    (hd : ∀ i ∈ r.active, ∀ d ∈ A i, d ∉ r.D i → 1 ≤ b i d) :
    r.loss f F ≤ c * ∑ i ∈ I, ∑ d ∈ P, b i d := by
  refine (r.truncation f F A hA hD hw hx).trans ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hI (fun i hi _ =>
    mul_nonneg hc (Finset.sum_nonneg (hb i hi))))
  refine Finset.sum_le_sum fun i hi => ?_
  have hpos : 0 < r.w i := by
    rw [hw i hi]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr (hA i hi))
  exact mul_le_mul ((div_le_iff₀ hpos).mpr (hρ i hi))
    (loss_majorant_row (hD i hi) (hp i hi) _ _ (hg i hi) (hd i hi) (hb i (hI hi)))
    (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)) hc

end SarnakK.Sampling
