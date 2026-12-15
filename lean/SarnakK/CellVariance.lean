module

public import SarnakK.CellLaw
public import SarnakK.MarkVariance

/-!
# Mixed first- and second-label marks in independent prime slots

In each slot a cell is sampled with probability p, followed by a
uniform first label in that cell. A slot can use either the first-label
hit or the exclusion-weighted second-label mark U. Each slot contributes
at most twice the atom budget plus eight times the reciprocal-norm
budget to the squared L² error. The latter budget is only needed for U.
All residue averages are finite uniform averages.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open scoped BigOperators Classical

section Cell

variable {I : Type} [Fintype I] {Z : I → Type} [∀ i, Fintype (Z i)]
  [∀ i, Nontrivial (Z i)]

variable [DecidableEq I] [Nontrivial I]

/-- A true flag chooses U, a false flag the ordinary hit. -/
def cell (b : Bool) (r : ∀ i, Z i) (z : ∀ i, Z i) : ℝ :=
  if b then 𝔼 i, U r i z else 𝔼 i, hit r i (z i)

theorem cell_mean (b : Bool) (r : ∀ i, Z i) : (𝔼 z, cell b r z) = 1 := by
  have hh (i : I) : (𝔼 z : (∀ j, Z j), hit r i (z i)) = 1 :=
    RecordFit.hit_mean r i
  cases b
  · change (𝔼 z : (∀ j, Z j), 𝔼 i, hit r i (z i)) = 1
    rw [Finset.expect_comm]
    simp only [hh, Fintype.expect_const]
  · change (𝔼 z, 𝔼 i, U r i z) = 1
    rw [Finset.expect_comm]
    simp only [U_mean, Fintype.expect_const]

theorem cell_comparison (b : Bool) (r : ∀ i, Z i) {η : ℝ} (h₀ : 0 ≤ η)
    (hc : b = true → ∑ i, (Fintype.card (Z i) : ℝ)⁻¹ ≤ η) (z : ∀ i, Z i) :
    0 ≤ cell b r z ∧ cell b r z ≤ Real.exp (2 * η) * cell false r z := by
  have hh : 0 ≤ (𝔼 i, hit r i (z i)) := by
    refine Finset.expect_nonneg fun i _ => ?_
    unfold hit
    split <;> positivity
  cases b
  · exact ⟨hh, le_mul_of_one_le_left hh (Real.one_le_exp_iff.mpr (by positivity))⟩
  · refine ⟨Finset.expect_nonneg (fun i _ => U_nonneg r i z), ?_⟩
    change (𝔼 i, U r i z) ≤ Real.exp (2 * η) * (𝔼 i, hit r i (z i))
    refine (Finset.expect_le_expect (s := Finset.univ) (fun i _ => U_le r i z)).trans ?_
    rw [← Finset.mul_expect, erase_mean (fun i => hit r i (z i))]
    exact mul_le_mul_of_nonneg_right ((penalty_exp (Z := Z)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hc rfl) (by norm_num)))) hh

private theorem raw_second (r : ∀ i, Z i) {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (ha : ∀ i, p * Fintype.card (Z i) ≤ d * Fintype.card I) :
    p * (𝔼 z, (cell false r z)^2) ≤ p + d := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simpa using hd
  let a : I → ℝ := fun _ => (Fintype.card I : ℝ)⁻¹
  have he (z : ∀ i, Z i) : cell false r z = RecordFit.mixture a r z := by
    change (𝔼 i, hit r i (z i)) = _
    rw [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm, Finset.mul_sum]
    rfl
  have hsum : ∑ i, a i = 1 := by
    simp only [a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hbound (i : I) : a i * Fintype.card (Z i) ≤ d / p := by
    rw [le_div_iff₀ h]
    calc
      _ = p * (Fintype.card (Z i) : ℝ) / Fintype.card I := by unfold a; ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (ha i)
  simp only [he]
  refine (mul_le_mul_of_nonneg_left (RecordFit.mixture_second a r hsum
    (fun _ => by unfold a; positivity) hbound) hp).trans_eq ?_
  rw [mul_add, mul_one, mul_div_cancel₀ _ h.ne']

end Cell

section Slot

variable {J : Type} [Fintype J] [DecidableEq J]
  {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] [∀ j, Nontrivial (I j)]
  {Z : ∀ j, I j → Type} [∀ j i, Fintype (Z j i)] [∀ j i, Nontrivial (Z j i)]

def slot (b : Bool) (p : J → ℝ) (r : ∀ j i, Z j i) (z : ∀ j i, Z j i) : ℝ :=
  ∑ j, p j * cell b (r j) (z j)

theorem slot_mean (b : Bool) (p : J → ℝ) (r : ∀ j i, Z j i) (hp : ∑ j, p j = 1) :
    (𝔼 z, slot b p r z) = 1 := by
  have he (j : J) : (𝔼 z : (∀ j i, Z j i), cell b (r j) (z j)) = 1 :=
    RecordFit.mark_mean (Z := fun j => ∀ i, Z j i)
      (fun k x (_ : Unit) => cell b (r k) x) (fun k _ => cell_mean b (r k)) j ()
  unfold slot
  rw [Finset.expect_sum_comm]
  simp only [← Finset.mul_expect, he, mul_one, hp]

theorem slot_second (b : Bool) (p : J → ℝ) (r : ∀ j i, Z j i)
    (hp : ∑ j, p j = 1) (hp₀ : ∀ j, 0 ≤ p j)
    {d η : ℝ} (hd : 0 ≤ d) (hη : 0 ≤ η)
    (ha : ∀ j i, p j * Fintype.card (Z j i) ≤ d * Fintype.card (I j))
    (hc : b = true → ∀ j, ∑ i, (Fintype.card (Z j i) : ℝ)⁻¹ ≤ η) :
    (𝔼 z, (slot b p r z)^2) ≤ Real.exp (d + 4 * η) := by
  have hraw : (𝔼 z, (slot false p r z)^2) ≤ 1 + d :=
    RecordFit.weighted_second (Z := fun j => ∀ i, Z j i) p
      (fun j => cell false (r j)) hp hp₀ (fun j => cell_mean false (r j))
      (fun j => raw_second (r j) (hp₀ j) hd (ha j))
  have hq (z : ∀ j i, Z j i) :
      (slot b p r z)^2 ≤ (Real.exp (2 * η))^2 * (slot false p r z)^2 := by
    have h (j : J) := cell_comparison b (r j) hη (fun h => hc h j) (z j)
    rw [← mul_pow]
    refine pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => mul_nonneg (hp₀ j) (h j).1)) ?_ 2
    unfold slot
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm (Real.exp _) (p j)]
    exact mul_le_mul_of_nonneg_left (h j).2 (hp₀ j)
  refine (Finset.expect_le_expect (s := Finset.univ) (fun z _ => hq z)).trans ?_
  rw [← Finset.mul_expect]
  have hex : 1 + d ≤ Real.exp d := by rw [add_comm]; exact Real.add_one_le_exp _
  refine (mul_le_mul_of_nonneg_left (hraw.trans hex) (sq_nonneg _)).trans_eq ?_
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end Slot

theorem mixed_mark_variance {S : Type} [Fintype S] [DecidableEq S]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    [∀ s j, Nontrivial (I s j)] {Z : ∀ s j, I s j → Type}
    [∀ s j i, Fintype (Z s j i)] [∀ s j i, Nontrivial (Z s j i)]
    (b : S → Bool) (p : ∀ s, J s → ℝ) (r : ∀ s j i, Z s j i) (d η : S → ℝ)
    (hp : ∀ s, ∑ j, p s j = 1) (hp₀ : ∀ s j, 0 ≤ p s j)
    (hd : ∀ s, 0 ≤ d s) (hη : ∀ s, 0 ≤ η s)
    (ha : ∀ s j i, p s j * Fintype.card (Z s j i) ≤ d s * Fintype.card (I s j))
    (hc : ∀ s, b s = true → ∀ j, ∑ i, (Fintype.card (Z s j i) : ℝ)⁻¹ ≤ η s)
    (hcost : ∑ s, (d s + 4 * η s) ≤ 1/2) :
    (𝔼 z : (∀ s j i, Z s j i),
      ((∏ s, slot (b s) (p s) (r s) (z s)) - 1)^2) ≤ 2 * ∑ s, (d s + 4 * η s) := by
  refine RecordFit.product_variance (X := fun s => ∀ j i, Z s j i)
    (fun s => slot (b s) (p s) (r s)) (fun s => d s + 4 * η s)
    (fun s => slot_mean _ _ _ (hp s))
    (fun s => slot_second _ _ _ (hp s) (hp₀ s) (hd s) (hη s) (ha s) (hc s)) ?_ hcost
  exact Finset.sum_nonneg (fun s _ => add_nonneg (hd s) (mul_nonneg (by norm_num) (hη s)))

end SarnakK.CellLaw
