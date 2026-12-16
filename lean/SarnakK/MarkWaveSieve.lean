module

public import SarnakK.MarkWaveGram

/-!
# Mean absolute discrepancy on residue classes

Dualizing the absolute values introduces one real function on each
quotient. Its constant part drops out because the original function
has sum zero. The resulting estimate is valid for arbitrary boxes
and quotient groups satisfying the stated covering bounds.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open scoped BigOperators Classical

variable {V L : Type} [Fintype V] [Fintype L] [Nonempty L]

omit [Fintype V] in
theorem sign_dual (f : L → ℝ) (h : ∑ r, f r = 0) :
    ∃ g : L → ℝ, (∑ r, g r = 0) ∧ (∀ r, |g r| ≤ 1) ∧
      ∑ r, |f r| = 2 * ∑ r, f r * g r := by
  let a := fun r => if 0 ≤ f r then (1:ℝ) else 0
  let m := 𝔼 r, a r
  have hm : 0 ≤ m := Finset.expect_nonneg (fun r _ => by unfold a; split <;> simp)
  have hm' : m ≤ 1 := Finset.expect_le Finset.univ_nonempty
    (fun r _ => by unfold a; split <;> simp)
  refine ⟨fun r => a r-m,?_,?_,?_⟩
  · rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold m
    rw [Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),sub_self]
  · intro r
    dsimp only [a]
    split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have he (r : L) : |f r| = 2 * (f r * a r) - f r := by
      unfold a
      split
      next h => rw [abs_of_nonneg h]; ring
      next h => rw [abs_of_neg (lt_of_not_ge h)]; ring
    simp only [he,mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,h,
      zero_mul,sub_zero]

theorem row_dual (q : V → L) (f : V → ℝ) (h : ∑ v, f v = 0) :
    ∃ g : L → ℝ, (∑ r, g r = 0) ∧ (∀ r, |g r| ≤ 1) ∧
      ∑ r, |∑ v : {v // q v = r}, f v.val| = 2 * ∑ v, f v * g (q v) := by
  obtain ⟨g,hg,hg',he⟩ := sign_dual (fun r => ∑ v : {v // q v = r}, f v.val)
    ((Fintype.sum_fiberwise q f).trans h)
  refine ⟨g,hg,hg',he.trans ?_⟩
  rw [← Fintype.sum_fiberwise q (fun v => f v * g (q v))]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ => by rw [v.property]

variable {G D : Type} [AddCommGroup G] [Fintype D] {R : D → Type}
    [∀ d, AddCommGroup (R d)] [∀ d, Fintype (R d)]
    {B : Finset G} {q : ∀ d, G →+ R d} {θ : ℝ}

def discrepancy (Q : Finset G) (q : ∀ d, G →+ R d) (f : ↥Q → ℝ) :=
  ∑ i, ∑ r, |∑ x : {x : ↥Q // q i x.val = r}, f x.val|

theorem PairMix.sieve (h : PairMix B q θ) (n : ℕ) (Q : ℕ → Finset G)
    (hQ : ∀ i, ∀ x ∈ Q i, ∀ b ∈ B, x-b ∈ Q (i+1))
    {f : ↥(Q 0) → ℝ} (hf : ∑ v, f v = 0) {c : ℝ} (hc : ∀ v, |f v| ≤ c) :
    discrepancy (Q 0) q f ^ 2 ≤
      4 * ((Q 0).card * c^2) *
        ((Q n).card * (Fintype.card D * (1 + Fintype.card D * θ^n))) := by
  choose g hg hu he using fun i => row_dual (fun v : ↥(Q 0) => q i v.val) f hf
  let F := fun x => ∑ i, g i (q i x)
  have heq : discrepancy (Q 0) q f = 2 * ∑ v, f v * F v.val := by
    unfold discrepancy
    rw [Finset.sum_congr rfl (fun i _ => he i),← Finset.mul_sum,Finset.sum_comm]
    simp only [F,Finset.mul_sum]
  have hb : ∑ v, f v ^ 2 ≤ (Q 0).card * c^2 := by
    refine (Finset.sum_le_sum (g := fun _ => c^2) ?_).trans_eq ?_
    · exact fun v _ => sq_le_sq.mpr ((hc v).trans (le_abs_self c))
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  have he' := h.energy hg hu n Q hQ
  have he'' : ∑ x : ↥(Q 0), F x.val ^ 2 ≤
      (Q n).card * (Fintype.card D * (1 + Fintype.card D * θ^n)) := by
    rw [Finset.sum_coe_sort (Q 0) (fun x => F x ^ 2)]
    exact he'
  rw [heq,mul_pow,show (2:ℝ)^2=4 by norm_num,mul_assoc (4:ℝ)]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_mul_sq_le_sq_mul_sq _ f
    (fun x => F x.val)).trans
    (mul_le_mul hb he'' (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))) (by norm_num)

end SarnakK.PrimeTransfer.MarkWave
