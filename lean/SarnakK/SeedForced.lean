module

public import SarnakK.SeedVariance

/-!
# Forced small divisors and the lower tail at a queried site

The same argument works at the centre and at shifted sites. The
shifted site only needs containment of the forced primes and of the
free hits. No independence with the multiplicity test is required.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Finset
open scoped Classical BigOperators

variable {α X : Type} [Fintype X] [Nonempty X]
    {S : Finset α} {w : α → ℝ} {H : X → Finset α}

omit [Nonempty X] in
theorem HitLaw.restrict (h : HitLaw S w H) {A : Finset α} (hs : A ⊆ S) :
    HitLaw A w (fun x => H x ∩ A) := by
  refine ⟨fun _ => inter_subset_right,?_⟩
  intro B hb
  refine Eq.trans (expect_congr rfl fun x _ => ?_) (h.2 B (hb.trans hs))
  simp only [Finset.subset_inter_iff,hb,and_true]

set_option maxHeartbeats 600000 in
theorem HitLaw.few_forced (h : HitLaw S w H) (hw : ∀ i ∈ S, 0 ≤ w i)
    {F : Finset α} (hF : F ⊆ S) (Z : X → X) (σ : X ≃ X)
    (hz : ∀ x, F ∪ H (σ x) ⊆ H (Z x))
    {t : ℝ} (ht : 0 < t) {j : ℕ}
    (hj : (j:ℝ) + t ≤ (∑ i ∈ S, w i) - ∑ i ∈ F, w i) :
    (𝔼 x, if (H (Z x)).card < F.card + j then (1:ℝ) else 0) ≤
      (∑ i ∈ S, w i) / t^2 := by
  let A := S \ F
  have sub : A ⊆ S := sdiff_subset
  have hμ : (∑ i ∈ A, w i) ≤ ∑ i ∈ S, w i :=
    sum_le_sum_of_subset_of_nonneg sub fun i hi _ => hw i hi
  have hμ' : (j:ℝ) + t ≤ ∑ i ∈ A, w i := by
    unfold A
    linarith only [hj,sum_sdiff hF (f := w)]
  let g (y : X) := if t ≤ |((H y ∩ A).card : ℝ) - ∑ i ∈ A, w i| then (1:ℝ) else 0
  have htail : (𝔼 y, g y) ≤ (∑ i ∈ S, w i) / t^2 :=
    ((h.restrict sub).chebyshev ht).trans (div_le_div_of_nonneg_right hμ (sq_nonneg _))
  have he : (𝔼 x, g (σ x)) = 𝔼 y, g y := Fintype.expect_equiv σ _ _ fun _ => rfl
  refine le_trans (expect_le_expect ?_) (he.trans_le htail)
  intro x _
  have hd : Disjoint F (H (σ x) ∩ A) :=
    disjoint_left.mpr fun _ hf hx => (mem_sdiff.mp (mem_inter.mp hx).2).2 hf
  have hc : F.card + (H (σ x) ∩ A).card ≤ (H (Z x)).card := by
    rw [← card_union_of_disjoint hd]
    exact card_le_card ((union_subset_union (Subset.refl _) inter_subset_left).trans (hz x))
  unfold g
  split
  · rename_i hx
    have hc' : ((H (σ x) ∩ A).card : ℝ) < j := by exact_mod_cast (show
      (H (σ x) ∩ A).card < j by omega)
    rw [ite_eq_left (by
      linarith only [hc',hμ',neg_le_abs (((H (σ x) ∩ A).card : ℝ) - ∑ i ∈ A, w i)])]
  · split <;> norm_num

end SarnakK.Seed
