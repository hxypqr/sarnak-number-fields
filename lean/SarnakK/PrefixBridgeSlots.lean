module

public import SarnakK.CellVariance

/-!
# The complete finite prefix distribution

First choose an initial divisor, then choose a cell independently
in each slot and a uniform first label in that cell. The second mark
uses all the other labels of the cell. Summing the resulting weights
over actual records gives the product to which the cell variance
estimate applies.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open scoped Classical BigOperators

variable {S : Type} [Fintype S] [DecidableEq S]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    [∀ s j, Nontrivial (I s j)] {Z : ∀ s j, I s j → Type}
    [∀ s j i, Fintype (Z s j i)] [∀ s j i, Nontrivial (Z s j i)]
    (p : ∀ s, J s → ℝ) (r : ∀ s j i, Z s j i)
    {A : Type} [Fintype A] (a : A → ℝ)

def slotAtom (z : ∀ s j i, Z s j i) (s : S) (u : Σ j, I s j) : ℝ :=
  p s u.1 * U (r s u.1) u.2 (z s u.1) / Fintype.card (I s u.1)

omit [Fintype S] [DecidableEq S] [∀ s, DecidableEq (J s)] [∀ s j, Nontrivial (I s j)]
    [∀ s j i, Nontrivial (Z s j i)] in
theorem slotAtom_sum (z : ∀ s j i, Z s j i) (s : S) :
    (∑ u, slotAtom p r z s u) = slot true (p s) (r s) (z s) := by
  rw [Fintype.sum_sigma,slot]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∑ i, p s j * U (r s j) i (z s j) / Fintype.card (I s j)) =
    p s j * (𝔼 i, U (r s j) i (z s j))
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_div,← Finset.mul_sum,← mul_div_assoc]

def prefixAtom (z : ∀ s j i, Z s j i) (u : A × (∀ s, Σ j, I s j)) : ℝ :=
  a u.1 * ∏ s, slotAtom p r z s (u.2 s)

omit [∀ s, DecidableEq (J s)] [∀ s j, Nontrivial (I s j)]
    [∀ s j i, Nontrivial (Z s j i)] in
theorem prefixAtom_sum (ha : ∑ x, a x = 1) (z : ∀ s j i, Z s j i) :
    (∑ u, prefixAtom p r a z u) = ∏ s, slot true (p s) (r s) (z s) := by
  rw [Fintype.sum_prod_type]
  simp only [prefixAtom,← Finset.mul_sum,← Finset.sum_mul,ha,one_mul]
  rw [← Fintype.prod_sum (slotAtom p r z)]
  exact Finset.prod_congr rfl fun s _ => slotAtom_sum p r z s

set_option maxHeartbeats 1000000 in
theorem prefixAtom_variance (ha : ∑ x, a x = 1) (d η : S → ℝ)
    (hp : ∀ s, ∑ j, p s j = 1) (hp₀ : ∀ s j, 0 ≤ p s j)
    (hd : ∀ s, 0 ≤ d s) (hη : ∀ s, 0 ≤ η s)
    (hatom : ∀ s j i, p s j * Fintype.card (Z s j i) ≤ d s * Fintype.card (I s j))
    (hrecip : ∀ s j, ∑ i, (Fintype.card (Z s j i) : ℝ)⁻¹ ≤ η s)
    (hcost : ∑ s, (d s + 4 * η s) ≤ 1/2)
    {X B : Type} [Fintype X] [Fintype B] (E : X ≃ (∀ s j i, Z s j i))
    (F : B ≃ A × (∀ s, Σ j, I s j)) (w : X → B → ℝ)
    (hw : ∀ x b, w x b = prefixAtom p r a (E x) (F b)) :
    (𝔼 x, ((∑ b, w x b) - 1)^2) ≤ 2 * ∑ s, (d s + 4 * η s) := by
  have hv := mixed_mark_variance (fun _ => true) p r d η hp hp₀ hd hη hatom
    (fun s _ => hrecip s) hcost
  refine le_trans (le_of_eq (Fintype.expect_equiv E _ _ ?_)) hv
  intro x
  have he : ∑ b, w x b = ∑ u, prefixAtom p r a (E x) u :=
    Fintype.sum_equiv F _ _ (hw x)
  rw [he,prefixAtom_sum p r a ha]

/-- For fixed cells, summing the normalized divisibility marks restores
the initial weight and one two-label weight per slot. -/
omit [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)] [∀ s j, Nontrivial (I s j)]
    [∀ s j i, Nontrivial (Z s j i)] in
theorem prefixAtom_group (z : ∀ s j i, Z s j i) (j : ∀ s, J s)
    (H : A → ℝ) (m : A × (∀ s, I s (j s)) → ℝ)
    (hm : ∀ u, m u = H u.1 * ∏ s, hit (r s (j s)) (u.2 s) (z s (j s) (u.2 s))) :
    (∑ u, m u * prefixAtom p r a z (u.1,fun s => ⟨j s,u.2 s⟩)) =
      (∏ s, p s (j s)) * ((∑ x, a x * H x) * ∏ s, L (r s (j s)) (z s (j s))) := by
  let f := fun s (i : I s (j s)) =>
    hit (r s (j s)) i (z s (j s) i) * slotAtom p r z s ⟨j s,i⟩
  have hf (s : S) : (∑ i, f s i) = p s (j s) * L (r s (j s)) (z s (j s)) := by
    rw [L,Fintype.expect_eq_sum_div_card,Finset.sum_div,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f first slotAtom
    dsimp only
    ring
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ x, ∑ v : ∀ s, I s (j s), a x * H x * ∏ s, f s (v s) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
      unfold prefixAtom f
      rw [hm,Finset.prod_mul_distrib]
      dsimp only
      ring
    _ = _ := by
      simp only [← Finset.mul_sum,← Finset.sum_mul,← Fintype.prod_sum f,hf,
        Finset.prod_mul_distrib]
      ring

/-- The sampled law uses unnormalized divisibility indicators. A common
lower bound for the prefix norms supplies the factor lost on restriction. -/
omit [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)] [∀ s j, Nontrivial (I s j)]
    [∀ s j i, Nontrivial (Z s j i)] in
theorem prefixAtom_group_le (z : ∀ s j i, Z s j i) (j : ∀ s, J s)
    (H : A → ℝ) {β : Type} (s : Finset β) (E : ↥s ≃ A × (∀ t, I t (j t)))
    (m N w : β → ℝ) (hm : ∀ i ∈ s, 0 ≤ m i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (he : ∀ i : ↥s, w i.val = prefixAtom p r a z ((E i).1,fun t => ⟨j t,(E i).2 t⟩))
    (hn : ∀ i : ↥s, N i.val * m i.val = H (E i).1 *
      ∏ t, hit (r t (j t)) ((E i).2 t) (z t (j t) ((E i).2 t)))
    {d : ℝ} (hd : 0 < d) (hl : ∀ i ∈ s, d ≤ N i) :
    (∑ i ∈ s, m i * w i) ≤
      ((∏ t, p t (j t)) / d) * ((∑ x, a x * H x) * ∏ t, L (r t (j t)) (z t (j t))) := by
  let h := fun u => N (E.symm u).val * m (E.symm u).val
  have hh := prefixAtom_group p r a z j H h (by
    intro u
    obtain ⟨i,rfl⟩ := E.surjective u
    unfold h
    rw [E.symm_apply_apply]
    exact hn i)
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,← hh,Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (hl i hi) (mul_nonneg (hm i hi) (hw i hi)))) (le_of_eq ?_)
  rw [← Finset.sum_attach]
  refine Fintype.sum_equiv E _ _ fun i => ?_
  rw [he]
  unfold h
  rw [E.symm_apply_apply]
  ring

end SarnakK.CellLaw
