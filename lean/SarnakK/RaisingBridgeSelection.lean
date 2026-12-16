module

public import SarnakK.RaisingBridgeInformation

/-!
# One observation controls both information budgets

Penalize each revealed prime by the log of its label alphabet.
Comparing with the empty observation bounds the total residue deficit.
Comparing with each one-coordinate extension controls the information
of the remaining ordered pairs.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Real Information
open scoped Classical

variable {X D : Type} [Fintype X] [Fintype D]
  {L R : D → Type} [∀ d, Fintype (L d)] [∀ d, Nonempty (L d)] [∀ d, Fintype (R d)]

def revealLabels (a : ∀ d, X → L d) (G : Finset D) (x : X) (i : ↥G) : L i.val :=
  a i.val x

omit [Fintype X] [Fintype D] [∀ d, Fintype (L d)] [∀ d, Nonempty (L d)] in
theorem revealLabels_insert (a : ∀ d, X → L d) (G : Finset D) (j : D) (x y : X) :
    revealLabels a (insert j G) x = revealLabels a (insert j G) y ↔
    revealLabels a G x = revealLabels a G y ∧ a j x = a j y := by
  constructor
  · intro h
    refine ⟨?_,congrFun h ⟨j,Finset.mem_insert_self ..⟩⟩
    funext i
    exact congrFun h ⟨i.val,Finset.mem_insert_of_mem i.property⟩
  · rintro ⟨h,hj⟩
    funext ⟨i,hi⟩
    change a i x = a i y
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hj
    · exact congrFun h ⟨i,hi⟩

omit [Fintype D] in
theorem revealLabels_size (G : Finset D) (c : D → ℝ)
    (hc : ∀ d, log (Fintype.card (L d)) ≤ c d) :
    log (Fintype.card (∀ i : ↥G, L i.val)) ≤ ∑ d ∈ G, c d := by
  have hn (i : ↥G) : (Fintype.card (L i.val) : ℝ) ≠ 0 := by positivity
  rw [Fintype.card_pi, Nat.cast_prod, log_prod (fun i _ => hn i), ← Finset.sum_coe_sort G c]
  exact Finset.sum_le_sum fun i _ => hc _

set_option maxHeartbeats 1200000 in
theorem select_lift_labels (p : X → ℝ) (a : ∀ d, X → L d)
    (b : ∀ d, X → R d) (u : ∀ d, R d → ℝ) (w c : D → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (hu : ∀ d y, 0 < u d y) (hu1 : ∀ d, ∑ y, u d y = 1)
    {C W θ : ℝ} (hC : 0 < C) (hd : ProductDensity p b u C)
    (hW : 0 ≤ W) (hw : ∀ d, 0 ≤ w d) (hw' : ∀ d, w d ≤ W)
    (hc : ∀ d, log (Fintype.card (L d)) ≤ c d) (ht : 0 < θ) :
    ∃ G : Finset D, (∑ d ∈ G, c d) ≤ (∑ d, w d * c d) / θ ∧
      (∑ d, w d * residueKL p (b d) (revealLabels a G) (u d)) ≤
        W * (log C + (∑ d, w d * c d) / θ) ∧
      (∀ j, ∑ d, w d * pairKL p (a d) (a j) (revealLabels a G) ≤ θ * c j) ∧
      (∑ j, w j * ∑ d, w d * pairKL p (a d) (a j) (revealLabels a G)) ≤
        θ * ∑ j, w j * c j := by
  let H (G : Finset D) := ∑ d, w d * conditionalEntropy p (a d) (revealLabels a G)
  let score (G : Finset D) := H G + θ * ∑ d ∈ G, c d
  obtain ⟨G,_,hmin⟩ := Finset.exists_min_image Finset.univ score Finset.univ_nonempty
  have hnon : 0 ≤ H G := Finset.sum_nonneg fun d _ => mul_nonneg (hw d)
    (conditionalEntropy_bounds p (a d) (revealLabels a G) hp h1).1
  have hmax : H ∅ ≤ ∑ d, w d * c d := Finset.sum_le_sum fun d _ =>
    mul_le_mul_of_nonneg_left ((conditionalEntropy_bounds p (a d)
      (revealLabels a ∅) hp h1).2.trans (hc d)) (hw d)
  have hbudget : (∑ d ∈ G, c d) ≤ (∑ d, w d * c d) / θ := by
    have h := hmin ∅ (Finset.mem_univ _)
    simp only [score, Finset.sum_empty, mul_zero, add_zero] at h
    exact (le_div_iff₀ ht).mpr (by linarith only [h,hmax,hnon])
  have hpair (j : D) : ∑ d, w d * pairKL p (a d) (a j) (revealLabels a G) ≤ θ * c j := by
    have hdrop : H G - H (insert j G) ≤ θ * c j := by
      by_cases hj : j ∈ G
      · rw [Finset.insert_eq_of_mem hj,sub_self]
        have hc₀ : 0 ≤ c j := ((conditionalEntropy_bounds p (a j)
          (revealLabels a G) hp h1).1.trans (conditionalEntropy_bounds p (a j)
          (revealLabels a G) hp h1).2).trans (hc j)
        exact mul_nonneg ht.le hc₀
      have h := hmin (insert j G) (Finset.mem_univ _)
      simp only [score,Finset.sum_insert hj] at h
      linarith only [h]
    refine le_trans (le_of_eq ?_) hdrop
    unfold H
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by
      rw [pairKL_drop p (a d) (a j) _ _ hp (revealLabels_insert a G j), mul_sub]
  refine ⟨G,hbudget,?_,hpair,?_⟩
  · have h := total_residueKL p b u (revealLabels a G) hp h1 hu hC hd
    have ht' := h.trans (add_le_add le_rfl ((revealLabels_size G c hc).trans hbudget))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht' hW)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (hw' d)
      (residueKL_nonneg p (b d) _ _ hp (hu d) (hu1 d))
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm θ]
    exact mul_le_mul_of_nonneg_left (hpair j) (hw j)

end SarnakK.PrimeTransfer
