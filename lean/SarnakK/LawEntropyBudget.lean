module

public import SarnakK.LawEntropyStage
public import SarnakK.IdealPair

/-!
# Explicit costs for a batch of cells

Averaging the per-row bound removes the number of possible rows. A
constant preceding-word cost can therefore be estimated using the
product of upper norm bounds and one exclusion penalty per slot.
The public record has a separate exact logarithmic cost.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open scoped BigOperators NumberField Classical

variable {S : Type} [Fintype S] [DecidableEq S]
    {I : S → Type} [∀ s, Fintype (I s)] [∀ s, Nontrivial (I s)]
    (Z : ∀ s, I s → Type) [∀ s i, Fintype (Z s i)]
    (A : S → ℝ)

def slotPenalty (s : S) : ℝ :=
  Real.exp (2 * ∑ i, (Fintype.card (Z s i) : ℝ)⁻¹) * A s /
    ((Fintype.card (I s) : ℝ) - 1)

omit [Fintype S] [DecidableEq S] in
theorem slotPenalty_nonneg (hA : ∀ s, 0 ≤ A s) (s : S) : 0 ≤ slotPenalty Z A s := by
  have h : 1 ≤ (Fintype.card (I s) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (I s) from Fintype.card_pos)
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hA s)) (sub_nonneg.mpr h)

omit [∀ s, Nontrivial (I s)] in
theorem stageBound_sum (M : ℝ) :
    (∑ d, stageBound Z M A d) =
      M * ∏ s, ((𝔼 i, (Fintype.card (Z s i) : ℝ)) * slotPenalty Z A s) := by
  let f (s : S) (i : I s) := (Fintype.card (Z s i) : ℝ) * slotPenalty Z A s
  have he := expect_prod_coords (Z := I) f
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_div] at he
  simp only [f,← Finset.expect_mul] at he
  rw [← he,Finset.mul_sum]
  rfl

theorem stageBound_total {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ s i, (Fintype.card (Z s i) : ℝ) ≤ A s) :
    (∑ d, stageBound Z M A d) ≤ M * (∏ s, A s) * ∏ s, slotPenalty Z A s := by
  have ha (s : S) : 0 ≤ A s :=
    le_trans (Nat.cast_nonneg _) (hA s (Classical.arbitrary _))
  rw [stageBound_sum,mul_assoc,← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ ?_) hM
  · exact fun s _ => mul_nonneg (Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _)
      (slotPenalty_nonneg Z A ha s)
  intro s _
  have he : (𝔼 i, (Fintype.card (Z s i) : ℝ)) ≤ A s := by
    refine (Finset.expect_le_expect (s := Finset.univ) (fun i _ => hA s i)).trans_eq ?_
    exact Fintype.expect_const _
  exact mul_le_mul_of_nonneg_right he (slotPenalty_nonneg Z A ha s)

theorem stage_information {M β c θ : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ β)
    (hc : 0 ≤ c) (ht : 0 < θ) (hA : ∀ s i, (Fintype.card (Z s i) : ℝ) ≤ A s) :
    (∑ d, stageBound Z M A d * β * c) / θ ≤
      (M * (∏ s, A s) * ∏ s, slotPenalty Z A s) * β * c / θ := by
  rw [← Finset.sum_mul,← Finset.sum_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (stageBound_total Z A hM hA) hb)
      hc) ht.le

omit [∀ s, Nontrivial (I s)] in
theorem stage_message_cost {c θ : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ θ)
    (hn : ∀ s, (Fintype.card (I s) : ℝ) ≤ A s) :
    θ * (∑ _ : (∀ s, I s), c) ≤ θ * ((∏ s, A s) * c) := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_pi,Nat.cast_prod]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun s _ => hn s)) hc) ht

theorem public_cost {K J : Type} [Field K] [NumberField K]
    [Fintype J] [DecidableEq J] (q : Ideal (𝓞 K)) (p : J → Ideal (𝓞 K))
    [Fintype (𝓞 K ⧸ q)] [∀ j, Fintype (𝓞 K ⧸ p j)] :
    Real.log (2 * (Fintype.card ((𝓞 K ⧸ q) × (∀ j, 𝓞 K ⧸ p j)) : ℝ)) =
      Real.log (2 * (Ideal.absNorm q : ℝ)) + ∑ j, Real.log (Ideal.absNorm (p j)) := by
  rw [Fintype.card_prod,Nat.cast_mul,← mul_assoc,Real.log_mul (by positivity) (by positivity),
    Fintype.card_pi,Nat.cast_prod,Real.log_prod (fun j _ => by positivity)]
  simp only [ideal_quotient_card]

end SarnakK.CellLaw
