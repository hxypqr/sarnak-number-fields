module

public import SarnakK.WordDictionary

/-!
# One marked cost controls every displaced row

A displacement may depend on the prime label. Translation preserves
the mark exactly when the displacement is in that prime ideal. The
other labels need not have this property for the same displacement.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I]
    (p : I → Ideal (𝓞 K)) (z : 𝓞 K ⧸ (⨅ i, p i))

def labelWeight (i : I) (x : 𝓞 K) : ℝ :=
  if Quotient.out z + x ∈ p i then (Ideal.absNorm (p i) : ℝ) else 0

omit [Fintype I] in
theorem labelWeight_nonneg (i : I) (x : 𝓞 K) : 0 ≤ labelWeight p z i x := by
  unfold labelWeight
  split <;> positivity

omit [Fintype I] in
theorem labelWeight_add (i : I) {a : 𝓞 K} (ha : a ∈ p i) (x : 𝓞 K) :
    labelWeight p z i (x+a) = labelWeight p z i x := by
  have he : Quotient.out z + (x+a) ∈ p i ↔ Quotient.out z + x ∈ p i := by
    rw [← add_assoc]
    constructor
    · intro h
      simpa using (p i).sub_mem h ha
    · exact fun h => (p i).add_mem h ha
  simp only [labelWeight,he]

def enlargedCost (C E : Finset (𝓞 K)) (g : 𝓞 K → ℝ) : ℝ :=
  (∑ x ∈ E, wordMark p z x * g x) / C.card

theorem enlargedCost_nonneg (C E : Finset (𝓞 K)) {g : 𝓞 K → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ enlargedCost p z C E g :=
  div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (wordMark_nonneg _ _ _) (hg x))
    (Nat.cast_nonneg _)

theorem enlargedCost_displace (C E : Finset (𝓞 K)) (g : 𝓞 K → ℝ) (hg : ∀ x, 0 ≤ g x)
    (a : I → 𝓞 K) (ha : ∀ i, a i ∈ p i)
    (hs : ∀ i, ∀ x ∈ C, x + a i ∈ E) :
    (𝔼 i : I, 𝔼 x : ↥C, labelWeight p z i x.val * g (x.val + a i)) ≤
      enlargedCost p z C E g := by
  let f (i : I) (x : 𝓞 K) := labelWeight p z i x * g x
  have hrow (i : I) :
      (𝔼 x : ↥C, labelWeight p z i x.val * g (x.val + a i)) ≤
        (∑ x ∈ E, f i x) / C.card := by
    have hsub : C.image (fun x => x + a i) ⊆ E := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact hs i x hx
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := f i) hsub
      (fun x _ _ => mul_nonneg (labelWeight_nonneg p z i x) (hg x))
    rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)] at hsum
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_trans (le_of_eq ?_) hsum
    rw [← Finset.sum_coe_sort C (fun x => f i (x + a i))]
    exact Finset.sum_congr rfl fun x _ => by
      unfold f
      rw [labelWeight_add p z i (ha i)]
  refine (Finset.expect_le_expect fun i _ => hrow i).trans_eq ?_
  rw [← Finset.expect_div,Finset.expect_sum_comm]
  unfold enlargedCost
  congr 1
  exact Finset.sum_congr rfl fun x _ =>
    (Finset.expect_mul Finset.univ (fun i => labelWeight p z i x) (g x)).symm

end SarnakK
