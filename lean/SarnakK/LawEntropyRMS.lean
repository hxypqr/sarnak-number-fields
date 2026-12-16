module

public import SarnakK.LawEntropyAveraged

/-!
# Root mean square errors through the stages

The pointwise entropy inequality is applied with a uniform information
cost but a varying old loss. Take its root mean square with the actual
cell probabilities. The accumulated inequality charges each additive
error at most the product of all the volume factors.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw

variable {J : Type} [Fintype J]

theorem rms_step (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (hm : ∑ j, p j = 1)
    (f g : J → ℝ) (hg : ∀ j, 0 ≤ g j) {L δ : ℝ} (hl : 0 ≤ L) (hd : 0 ≤ δ)
    (h : ∀ j, Real.sqrt (f j) ≤ L * Real.sqrt (g j) + δ) :
    Real.sqrt (∑ j, p j * f j) ≤ L * Real.sqrt (∑ j, p j * g j) + δ := by
  have h₁ (j : J) (_ : j ∈ (Finset.univ : Finset J)) := hp j
  have h₂ (j : J) (_ : j ∈ (Finset.univ : Finset J)) := mul_nonneg (hp j) (hg j)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun j => p j * Real.sqrt (g j)) h₁ h₂ fun j _ => by
      rw [mul_pow,Real.sq_sqrt (hg j),sq,mul_assoc]
  rw [hm,one_mul] at hcs
  have ht := Real.le_sqrt_of_sq_le hcs
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have he (j) : p j * f j ≤ L^2 * (p j * g j) +
      2 * L * δ * (p j * Real.sqrt (g j)) + δ^2 * p j := by
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mp (h j)).2 (hp j)).trans_eq ?_
    rw [add_sq,mul_pow,Real.sq_sqrt (hg j)]
    ring
  refine (Finset.sum_le_sum (fun j _ => he j)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,← Finset.mul_sum,hm,mul_one,add_sq,mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg h₂)]
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * L * δ)]

theorem rms_replacement (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (hm : ∑ j, p j = 1)
    (f g : J → ℝ) (hg : ∀ j, 0 ≤ g j)
    {η δ E σ : ℝ} (hη : 0 ≤ η) (hd : 0 ≤ δ) (he : 0 ≤ E) (hs : 0 ≤ σ)
    (h : ∀ j, Real.sqrt (f j) ≤ Real.sqrt (η * g j) + δ)
    (havg : ∑ j, p j * g j ≤ E + σ) :
    Real.sqrt (∑ j, p j * f j) ≤
      Real.sqrt η * Real.sqrt E + (Real.sqrt η * Real.sqrt σ + δ) := by
  have ht : Real.sqrt (E + σ) ≤ Real.sqrt E + Real.sqrt σ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt he,Real.sq_sqrt hs]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  simp only [Real.sqrt_mul hη] at h
  refine (rms_step p hp hm f g hg (Real.sqrt_nonneg η) hd h).trans ?_
  rw [← add_assoc,← mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt havg).trans ht)
    (Real.sqrt_nonneg η)) _

variable {D : J → Type} [∀ j, Fintype (D j)]

def childWeight (p : J → ℝ) (q : ∀ j, D j → ℝ) (x : Σ j, D j) := p x.1 * q x.1 x.2

theorem childWeight_law (p : J → ℝ) (q : ∀ j, D j → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hm : ∑ j, p j = 1)
    (hq : ∀ j d, 0 ≤ q j d) (hn : ∀ j, ∑ d, q j d = 1) :
    (∑ x, childWeight p q x) = 1 ∧ ∀ x, 0 ≤ childWeight p q x := by
  refine ⟨?_,fun x => mul_nonneg (hp x.1) (hq x.1 x.2)⟩
  simp only [Fintype.sum_sigma,childWeight,← Finset.mul_sum,hn,mul_one,hm]

/-- The old loss is indexed by earlier choices only. The probability
of the next tuple and the index type may depend on the full history. -/
theorem rms_history (p : J → ℝ) (q : ∀ j, D j → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hm : ∑ j, p j = 1)
    (hq : ∀ j d, 0 ≤ q j d) (hn : ∀ j, ∑ d, q j d = 1)
    (f g : (Σ j, D j) → ℝ) (E : J → ℝ) (hg : ∀ x, 0 ≤ g x) (he : ∀ j, 0 ≤ E j)
    {η δ σ : ℝ} (hη : 0 ≤ η) (hd : 0 ≤ δ) (hs : 0 ≤ σ)
    (h : ∀ x, Real.sqrt (f x) ≤ Real.sqrt (η * g x) + δ)
    (havg : ∀ j, ∑ d, q j d * g ⟨j,d⟩ ≤ E j + σ) :
    Real.sqrt (∑ x, childWeight p q x * f x) ≤
      Real.sqrt η * Real.sqrt (∑ j, p j * E j) + (Real.sqrt η * Real.sqrt σ + δ) := by
  simp only [Fintype.sum_sigma,childWeight,mul_assoc,← Finset.mul_sum]
  refine rms_step p hp hm _ E he (Real.sqrt_nonneg η) (by positivity) ?_
  exact fun j => rms_replacement (q j) (hq j) (hn j) (fun d => f ⟨j,d⟩)
    (fun d => g ⟨j,d⟩) (fun _ => hg _) hη hd (he j) hs (fun _ => h _) (havg j)

theorem iterate_rms (n : ℕ) (e L δ : ℕ → ℝ)
    (hl : ∀ j < n, 1 ≤ L j) (hd : ∀ j < n, 0 ≤ δ j)
    (h : ∀ j < n, e (j+1) ≤ L j * e j + δ j) :
    e n ≤ (∏ j ∈ Finset.range n, L j) * (e 0 + ∑ j ∈ Finset.range n, δ j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ∀ j < n, 1 ≤ L j := fun j hj => hl j (Nat.lt_succ_of_lt hj)
    have hi := ih hn (fun j hj => hd j (Nat.lt_succ_of_lt hj))
      (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hl' := hl n (Nat.lt_succ_self n)
    have hL : 1 ≤ ∏ j ∈ Finset.range n, L j := by
      exact Finset.one_le_prod₀ fun j hj => hn j (Finset.mem_range.mp hj)
    have hp := one_le_mul_of_one_le_of_one_le hL hl'
    rw [Finset.prod_range_succ,Finset.sum_range_succ,← add_assoc,mul_add]
    refine (h n (Nat.lt_succ_self n)).trans (add_le_add ?_ ?_)
    · rw [mul_comm (∏ j ∈ Finset.range n, L j),mul_assoc]
      exact mul_le_mul_of_nonneg_left hi (zero_le_one.trans hl')
    exact le_mul_of_one_le_left (hd n (Nat.lt_succ_self n)) hp

end SarnakK.CellLaw
