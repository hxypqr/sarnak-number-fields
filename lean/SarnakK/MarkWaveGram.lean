module

public import SarnakK.MarkWaveWalk

/-!
# A large-sieve energy estimate from pairwise mixing

Every off-diagonal product descends to its own product quotient.
A common walk smooths all these products, with no independence
requirement on three or more directions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open scoped BigOperators Classical

variable {G D : Type} [AddCommGroup G] {R : D → Type}
    [∀ d, AddCommGroup (R d)] [∀ d, Fintype (R d)]
    {B : Finset G} {q : ∀ d, G →+ R d} {θ : ℝ}

structure PairMix (B : Finset G) (q : ∀ d, G →+ R d) (θ : ℝ) : Prop where
  nonempty : B.Nonempty
  nonneg : 0 ≤ θ
  pairs : ∀ i j, i ≠ j → Mixes B ((q i).prod (q j)) θ

variable {g : ∀ d, R d → ℝ}

theorem PairMix.cross (h : PairMix B q θ) (hc : ∀ i, ∑ r, g i r = 0)
    (hg : ∀ i r, |g i r| ≤ 1) (n : ℕ) (x : G) (i j : D) (hd : i ≠ j) :
    walk B n (fun y => g i (q i y) * g j (q j y)) x ≤ θ^n := by
  let f := fun z : R i × R j => g i z.1 * g j z.2
  have hz : ∑ z, f z = 0 := by
    simp only [f,Fintype.sum_prod_type,← Finset.mul_sum,hc,mul_zero,Finset.sum_const_zero]
  have hf : ∀ z, |f z| ≤ 1 := by
    intro z
    unfold f
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg i z.1)).trans (hg j z.2)
  have he := (h.pairs i j hd).walk_bound h.nonneg n hz zero_le_one hf x
  rw [mul_one] at he
  exact (le_abs_self _).trans he

variable [Fintype D]

theorem PairMix.gram (h : PairMix B q θ) (hc : ∀ i, ∑ r, g i r = 0)
    (hg : ∀ i r, |g i r| ≤ 1) (n : ℕ) (x : G) :
    walk B n (fun y => (∑ i, g i (q i y))^2) x ≤
      Fintype.card D * (1 + Fintype.card D * θ^n) := by
  have hh := h.nonneg
  have he (i j : D) :
      walk B n (fun y => g i (q i y) * g j (q j y)) x ≤
        (if i = j then 1 else 0) + θ^n := by
    by_cases hd : i = j
    · rw [ite_eq_left hd]
      refine (walk_le h.nonempty n ?_ x).trans (le_add_of_nonneg_right (by positivity))
      intro y
      exact (le_abs_self _).trans
        ((abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (hg _ _)).trans (hg _ _)))
    · rw [ite_eq_right hd,zero_add]
      exact h.cross hc hg n x i j hd
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  rw [walk_sum]
  trans ∑ i : D, ∑ j : D, ((if j = i then 1 else 0) + θ^n)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [walk_sum]
    exact Finset.sum_le_sum (fun j _ => he j i)
  · simp [Finset.sum_add_distrib,mul_add]

theorem PairMix.energy (h : PairMix B q θ) (hc : ∀ i, ∑ r, g i r = 0)
    (hg : ∀ i r, |g i r| ≤ 1) (n : ℕ) (Q : ℕ → Finset G)
    (hQ : ∀ i, ∀ x ∈ Q i, ∀ b ∈ B, x-b ∈ Q (i+1)) :
    ∑ y ∈ Q 0, (∑ i, g i (q i y))^2 ≤
      (Q n).card * (Fintype.card D * (1 + Fintype.card D * θ^n)) := by
  refine (walk_cover h.nonempty Q hQ n (fun _ => sq_nonneg _)).trans ?_
  refine (Finset.sum_le_sum (fun x _ => h.gram hc hg n x)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]

end SarnakK.PrimeTransfer.MarkWave
