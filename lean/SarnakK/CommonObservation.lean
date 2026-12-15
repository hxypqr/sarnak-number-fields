module

public import SarnakK.BoundedDifferences
public import SarnakK.MarkAverage
public import SarnakK.PairLipschitz
public import SarnakK.RowTail

/-!
# One observation for all top primes

Fix a prefix and the public part of its record. The independent residue
coordinates have arbitrary finite alphabets. The record, the target and
the fitted values may still depend on the whole residue vector. The
finite estimate below uses only the unmarked site weights, one- and
two-row mass bounds, and agreement with the fitted values at hits.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open scoped BigOperators Classical
open RecordExtension

variable {I V J : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype V] [Nonempty V] [Fintype J] [Nonempty J]
  {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]

def markVector (k : ∀ i, Z i → V → ℝ) (z : ∀ i, Z i) (v : V) (i : I) : ℝ :=
  k i (z i) v

def pairScore (W : V → ℝ) (k : ∀ i, Z i → V → ℝ) (A : V → I → ℝ)
    (z : ∀ i, Z i) : ℝ :=
  sites W (fun v => pairs (markVector k z v) (A v))

omit [Nonempty V] [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)] in
/-- The deterministic cap outside the good event. -/
theorem incident_cap (W : V → ℝ) (k : ∀ i, Z i → V → ℝ) {H : ℝ}
    (hH : 0 ≤ H)
    (hp : ∀ i j, i ≠ j → ∀ x y, sites W (fun v => k i x v * k j y v) ≤ H)
    (z : ∀ i, Z i) (i : I) :
    sites W (fun v => k i (z i) v * others (markVector k z v) i) ≤ H := by
  unfold sites others markVector
  simp only [Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun j _ => ?_
  by_cases h : i = j
  · simp only [ite_eq_left h, mul_zero, Finset.expect_const_zero]
    exact hH
  · simp only [ite_eq_right h]
    exact hp i j h _ _

omit [Nonempty I] [Nonempty V] in
theorem pairBias_identify (W : V → ℝ) (k : ∀ i, Z i → V → ℝ) (A : V → I → ℝ)
    (hmean : ∀ i v, (𝔼 x, k i x v) = 1) (z : ∀ i, Z i) :
    |sites W (fun v => pairBias (markVector k z v) (A v))| =
      |pairScore W k A z - (𝔼 y, pairScore W k A y)| := by
  let D := sites W (fun v => pairs (fun _ => 1) (A v))
  have hdiff (y : ∀ i, Z i) :
      sites W (fun v => pairBias (markVector k y v) (A v)) = D - pairScore W k A y := by
    simp only [D, pairScore, sites, pairBias, mul_sub, Finset.expect_sub_distrib]
  have hz : (𝔼 y, sites W (fun v => pairBias (markVector k y v) (A v))) = 0 :=
    pairBias_expect W k A hmean
  simp only [hdiff, Finset.expect_sub_distrib, Fintype.expect_const] at hz
  rw [hdiff, sub_eq_zero.mp hz, abs_sub_comm]

/-- Uniform two-mark deviation, with the exceptional event paid once. -/
theorem adaptive_pair_bias (W : V → ℝ) (k : ∀ i, Z i → V → ℝ)
    (A : J → V → I → ℝ) (pick : (∀ i, Z i) → J)
    {C b t : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (ht : 0 < t)
    (ht' : t * (16 * (4*C) / Fintype.card I) ≤ 1/2)
    (hW : ∀ v, 0 ≤ W v) (hk : ∀ i x v, 0 ≤ k i x v)
    (hmean : ∀ i v, (𝔼 x, k i x v) = 1) (hA : ∀ j v i, |A j v i| ≤ 1)
    (hs : ∀ i x, sites W (k i x) ≤ C)
    (hp : ∀ i j, i ≠ j → ∀ x y, sites W (fun v => k i x v * k j y v) ≤ (Fintype.card I : ℝ) * b) :
    (𝔼 z, |sites W (fun v => pairBias (markVector k z v) (A (pick z) v))|) ≤
      (Real.log (2 * Fintype.card J) + Fintype.card I *
        (t * (16 * (4*C) / Fintype.card I))^2) / t +
      2 * (4 * (Fintype.card I * b) + 4 * (4*C)) *
        (Fintype.card I * Real.exp (-C / b)) := by
  let G : Set (∀ i, Z i) := {z | ∀ i, sites W (fun v => k i (z i) v *
      others (markVector k z v) i) ≤ 4 * C}
  let f (j : J) := pairScore W k (A j)
  have hglobal (j : J) (z : ∀ i, Z i) : |f j z| ≤ 4 * (Fintype.card I * b) :=
    pair_bound k W (A j) _ hk hW (hA j) z (incident_cap W k (by positivity) hp z)
  have hgood (j : J) (z : ∀ i, Z i) (hz : z ∈ G) : |f j z| ≤ 4 * (4*C) :=
    pair_bound k W (A j) _ hk hW (hA j) z hz
  have hsamp := adaptive_good_set G hamming f pick (hamming_distance Z) hamming_one
    (by positivity) ht ht' (by positivity : 0 ≤ 4 * (4*C)) hglobal hgood
    (fun j z hz y hy => pair_lipschitz k W (A j) _ hk hW (hA j) z y hz hy)
  simp only [pairBias_identify W k _ hmean]
  refine hsamp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact row_bad_probability W k hC hb hW hk hmean hs hp

omit [Nonempty V] in
theorem adaptive_single_bias (W : V → ℝ) (k : ∀ i, Z i → V → ℝ)
    (A : J → V → I → ℝ) (pick : (∀ i, Z i) → J)
    {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (ht' : t * (8 * C / Fintype.card I) ≤ 1/2)
    (hW : ∀ v, 0 ≤ W v) (hk : ∀ i x v, 0 ≤ k i x v)
    (hmean : ∀ i v, (𝔼 x, k i x v) = 1) (hA : ∀ j v i, |A j v i| ≤ 1)
    (hs : ∀ i x, sites W (k i x) ≤ C) :
    (𝔼 z, |sites W (fun v => singleBias (markVector k z v) (A (pick z) v))|) ≤
      (Real.log (2 * Fintype.card J) + Fintype.card I *
        (t * (8 * C / Fintype.card I))^2) / t := by
  let f (j : J) (z : ∀ i, Z i) := sites W (fun v => singleBias (markVector k z v) (A j v))
  have hzero (j : J) : (𝔼 y, f j y) = 0 := singleBias_expect W k (A j) hmean
  have hd (a : J) (i : I) (z y : ∀ i, Z i) (hzy : ∀ j, j ≠ i → z j = y j) :
      |f a z - f a y| ≤ 8 * C / Fintype.card I := by
    have hupdate : Function.update y i (z i) = z := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · rw [Function.update_of_ne h, hzy j h]
    have h := singleBias_update W k (A a) hW hk (hA a) hs y i (z i)
    rw [hupdate] at h
    exact h
  have h := adaptive_bounded_differences f pick (by positivity) ht ht' hd
  simp only [hzero, sub_zero] at h
  exact h

/-- The common observation formed by deleting all the top marks at once.
The only deterministic requirements on the fitted rows are agreement at
hits and the two fit errors appearing on the right. -/
theorem common_observation (W : V → ℝ) (k : ∀ i, Z i → V → ℝ)
    (A : J → V → I → ℝ) (pick : (∀ i, Z i) → J)
    (fitted : (∀ i, Z i) → V → I → ℝ) (Y : (∀ i, Z i) → V → ℝ)
    {C b t : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (ht : 0 < t)
    (ht' : t * (16 * (4*C) / Fintype.card I) ≤ 1/2)
    (hW : ∀ v, 0 ≤ W v) (hk : ∀ i x v, 0 ≤ k i x v)
    (hmean : ∀ i v, (𝔼 x, k i x v) = 1) (hA : ∀ j v i, |A j v i| ≤ 1)
    (hs : ∀ i x, sites W (k i x) ≤ C)
    (hp : ∀ i j, i ≠ j → ∀ x y, sites W (fun v => k i x v * k j y v) ≤ (Fintype.card I : ℝ) * b)
    (hit : ∀ (z : ∀ i, Z i) v i, k i (z i) v ≠ 0 → A (pick z) v i = fitted z v i) :
    (𝔼 z, sites W (fun v => fit (markVector k z v) (fun _ => common (A (pick z) v)) (Y z v))) ≤
      4 * (𝔼 z, sites W (fun v => doubleFit (markVector k z v) (fitted z v) (Y z v))) +
      2 * (𝔼 z, sites W (fun v => fit (markVector k z v) (fitted z v) (Y z v))) +
      ((Real.log (2 * Fintype.card J) + Fintype.card I *
        (t * (16 * (4*C) / Fintype.card I))^2) / t +
       2 * (4 * (Fintype.card I * b) + 4 * (4*C)) * (Fintype.card I * Real.exp (-C / b))) +
      2 * ((Real.log (2 * Fintype.card J) + Fintype.card I *
        (t * (8 * C / Fintype.card I))^2) / t) := by
  let D (z : ∀ i, Z i) := |sites W (fun v => pairBias (markVector k z v) (A (pick z) v))|
  let E (z : ∀ i, Z i) := |sites W (fun v => singleBias (markVector k z v) (A (pick z) v))|
  have hpoint (z : ∀ i, Z i) :=
    adaptive_observation_bound W (Y z) (markVector k z) (fitted z) (fun _ : Unit => A (pick z))
      () hW (fun v i => hk i _ v) (hit z) (D z) (E z) (fun _ => le_rfl) (fun _ => le_rfl)
  have h₀ := Finset.expect_le_expect (s := Finset.univ) (fun z _ => hpoint z)
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect] at h₀
  have ht₁ : t * (8 * C / Fintype.card I) ≤ 1/2 :=
    le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by linarith only [hC] : 8 * C ≤ 16 * (4*C)) (Nat.cast_nonneg _)) ht.le) ht'
  refine h₀.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · exact adaptive_pair_bias W k A pick hC hb ht ht' hW hk hmean hA hs hp
  · exact mul_le_mul_of_nonneg_left (adaptive_single_bias W k A pick hC ht ht₁ hW hk hmean hA hs)
      (by norm_num)

end SarnakK.RecordFit
