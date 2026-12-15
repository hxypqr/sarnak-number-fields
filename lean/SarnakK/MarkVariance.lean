module

public import SarnakK.ProductAverage
public import SarnakK.ResidueObservation

/-!
# The second moment of a mixture of divisibility marks

The probability of choosing each prime is allowed to depend on its
norm. Distinct marks have mean product one under the product law, even
if their alphabet sizes coincide. The diagonal costs at most the largest
atom times its own alphabet size. Independent slots can have different
families of labels and different residue alphabets.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open scoped BigOperators Classical

section Single

variable {I : Type} {Z : I → Type} [∀ i, Fintype (Z i)]

def hit (r : ∀ i, Z i) (i : I) (x : Z i) : ℝ :=
  residueHit (fun j (_ : Unit) => r j) i x ()

variable [Fintype I] [DecidableEq I] [∀ i, Nonempty (Z i)]

def mixture (a : I → ℝ) (r : ∀ i, Z i) (z : ∀ i, Z i) : ℝ :=
  ∑ i, a i * hit r i (z i)

theorem hit_mean (r : ∀ i, Z i) (i : I) :
    (𝔼 z : (∀ j, Z j), hit r i (z i)) = 1 :=
  mark_mean (residueHit (fun j (_ : Unit) => r j)) (residueHit_mean _) i ()

theorem hit_moment (r : ∀ i, Z i) (i j : I) :
    (𝔼 z : (∀ k, Z k), hit r i (z i) * hit r j (z j)) =
      if i = j then (Fintype.card (Z i) : ℝ) else 1 := by
  by_cases h : i = j
  · subst j
    have hsq (x : Z i) :
        hit r i x * hit r i x = (Fintype.card (Z i) : ℝ) * hit r i x := by
      unfold hit residueHit
      split <;> simp
    rw [ite_eq_left rfl]
    simp only [hsq, ← Finset.mul_expect, hit_mean, mul_one]
  · rw [ite_eq_right h]
    exact mark_pair (residueHit (fun k (_ : Unit) => r k)) (residueHit_mean _) h ()

theorem mixture_mean (a : I → ℝ) (r : ∀ i, Z i) (ha : ∑ i, a i = 1) :
    (𝔼 z, mixture a r z) = 1 := by
  unfold mixture
  rw [Finset.expect_sum_comm]
  simp only [← Finset.mul_expect, hit_mean, mul_one, ha]

/-- A weighted average of independent unit-mass coordinates. The diagonal
cost can be estimated separately in each cell before weighting. -/
theorem weighted_second (a : I → ℝ) (f : ∀ i, Z i → ℝ)
    (ha : ∑ i, a i = 1) (ha₀ : ∀ i, 0 ≤ a i)
    (hf : ∀ i, (𝔼 x, f i x) = 1)
    {d : ℝ} (hd : ∀ i, a i * (𝔼 x, (f i x)^2) ≤ a i + d) :
    (𝔼 z : (∀ i, Z i), (∑ i, a i * f i (z i))^2) ≤ 1 + d := by
  let m (z : ∀ i, Z i) := ∑ i, a i * f i (z i)
  have hdg (i : I) :
      (𝔼 z : (∀ j, Z j), f i (z i) * f i (z i)) = 𝔼 x, (f i x)^2 := by
    rw [← expect_resample (Z := Z) (fun z => f i (z i) * f i (z i)) i]
    simp only [Function.update_self, sq, Fintype.expect_const]
  have hoff (i j : I) (h : i ≠ j) :
      (𝔼 z : (∀ k, Z k), f i (z i) * f j (z j)) = 1 :=
    mark_pair (fun k x (_ : Unit) => f k x) (fun k _ => hf k) h ()
  have hrow (i : I) :
      (𝔼 z : (∀ k, Z k), f i (z i) * m z) ≤ 1 + d := by
    unfold m
    simp only [Finset.mul_sum]
    rw [Finset.expect_sum_comm]
    calc
      _ ≤ ∑ j, (a j + if i = j then d else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hr (z : ∀ k, Z k) :
            f i (z i) * (a j * f j (z j)) = a j * (f i (z i) * f j (z j)) :=
          mul_left_comm _ _ _
        simp only [hr, ← Finset.mul_expect]
        by_cases h : i = j
        · subst j
          rw [hdg, ite_eq_left rfl]
          exact hd i
        · rw [hoff i j h, mul_one, ite_eq_right h, add_zero]
      _ = _ := by rw [Finset.sum_add_distrib, ha]; simp
  have he (z : ∀ i, Z i) :
      (m z)^2 = ∑ i, a i * (f i (z i) * m z) := by
    simp only [← mul_assoc, ← Finset.sum_mul, sq, m]
  change (𝔼 z, (m z)^2) ≤ 1 + d
  simp only [he]
  rw [Finset.expect_sum_comm]
  simp only [← Finset.mul_expect]
  refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hrow i) (ha₀ i))).trans_eq ?_
  rw [← Finset.sum_mul, ha, one_mul]

/-- With atom weight at most 2/(V N(i)), take d = 2/V. -/
theorem mixture_second (a : I → ℝ) (r : ∀ i, Z i)
    (ha : ∑ i, a i = 1) (ha₀ : ∀ i, 0 ≤ a i)
    {d : ℝ} (hd : ∀ i, a i * Fintype.card (Z i) ≤ d) :
    (𝔼 z, (mixture a r z)^2) ≤ 1 + d := by
  refine weighted_second a (hit r) ha ha₀
    (fun i => residueHit_mean (fun j (_ : Unit) => r j) i ()) ?_
  intro i
  have he (x : Z i) : (hit r i x)^2 = (Fintype.card (Z i) : ℝ) * hit r i x := by
    unfold hit residueHit
    split <;> simp [sq]
  have hm : (𝔼 x, hit r i x) = 1 := residueHit_mean (fun j (_ : Unit) => r j) i ()
  simp only [he, ← Finset.mul_expect, hm, mul_one]
  exact (hd i).trans (le_add_of_nonneg_left (ha₀ i))

end Single

section Slots

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The square of the L² error on any finite family of independent slots.
Different kinds of mark may be used in different slots. -/
theorem product_variance {X : J → Type} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (F : ∀ j, X j → ℝ) (d : J → ℝ) (hf : ∀ j, (𝔼 x, F j x) = 1)
    (hs : ∀ j, (𝔼 x, (F j x)^2) ≤ Real.exp (d j))
    (h₀ : 0 ≤ ∑ j, d j) (h₁ : ∑ j, d j ≤ 1/2) :
    (𝔼 z : (∀ j, X j), ((∏ j, F j (z j)) - 1)^2) ≤ 2 * ∑ j, d j := by
  let t := ∑ j, d j
  have hm : (𝔼 z : (∀ j, X j), ∏ j, F j (z j)) = 1 := by
    rw [expect_prod_coords F]
    simp only [hf, Finset.prod_const_one]
  have hq : (𝔼 z : (∀ j, X j), (∏ j, F j (z j))^2) ≤ Real.exp t := by
    simp only [← Finset.prod_pow]
    unfold t
    rw [expect_prod_coords (fun j x => (F j x)^2), Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun j _ => Finset.expect_nonneg fun x _ => sq_nonneg (F j x))
      (fun j _ => hs j)
  have hexp : Real.exp t ≤ 1 + 2 * t := by
    have h := Real.add_one_le_exp (-t)
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos t)] at h
    have hb : 1 ≤ (1 + 2 * t) * (-t + 1) := by
      unfold t
      nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
    calc
      _ ≤ ((1 + 2 * t) * (-t + 1)) * Real.exp t :=
        le_mul_of_one_le_left (Real.exp_pos _).le hb
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_of_le_one_right (by unfold t; positivity) h
  simp only [sub_sq, mul_one, one_pow, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Fintype.expect_const, ← Finset.mul_expect, hm]
  unfold t at hq hexp
  linarith only [hq, hexp]

theorem mark_variance {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    {Z : ∀ j, I j → Type} [∀ j i, Fintype (Z j i)] [∀ j i, Nonempty (Z j i)]
    (a : ∀ j, I j → ℝ) (r : ∀ j i, Z j i) (d : J → ℝ)
    (ha : ∀ j, ∑ i, a j i = 1) (ha₀ : ∀ j i, 0 ≤ a j i)
    (hd : ∀ j i, a j i * Fintype.card (Z j i) ≤ d j)
    (h₀ : 0 ≤ ∑ j, d j) (h₁ : ∑ j, d j ≤ 1/2) :
    (𝔼 z : (∀ j i, Z j i), ((∏ j, mixture (a j) (r j) (z j)) - 1)^2) ≤
      2 * ∑ j, d j := by
  refine product_variance (X := fun j => ∀ i, Z j i)
    (fun j => mixture (a j) (r j)) d (fun j => mixture_mean _ _ (ha j)) ?_ h₀ h₁
  intro j
  refine (mixture_second (a j) (r j) (ha j) (ha₀ j) (hd j)).trans ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

end Slots
end SarnakK.RecordFit
