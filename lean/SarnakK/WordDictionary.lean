module

public import SarnakK.WordTransfer
public import SarnakK.IdealEraseTime
public import SarnakK.IdealMoment

/-!
# One test per dictionary entry, chosen before the residue

The word index and exterior means may depend on the full residue. Only
the list of words and the tests chosen for them are fixed in advance.
The mean of the mark is computed on the common period, so the final
fitting term has constant one. No independence between the selected word
and any prime is assumed.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {I J : Type} [Fintype I]

def wordMark (p : I → Ideal (𝓞 K)) (z : 𝓞 K ⧸ (⨅ i, p i)) (x : 𝓞 K) : ℝ :=
  𝔼 i, if Quotient.out z + x ∈ p i then (Ideal.absNorm (p i) : ℝ) else 0

theorem wordMark_nonneg (p : I → Ideal (𝓞 K)) (z : 𝓞 K ⧸ (⨅ i, p i)) (x : 𝓞 K) :
    0 ≤ wordMark p z x := by
  refine Finset.expect_nonneg fun i _ => ?_
  split <;> positivity

variable [Nonempty I]

theorem wordMark_mean (p : I → Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ (⨅ i, p i))] (x : 𝓞 K) :
    (𝔼 z, wordMark p z x) = 1 := by
  unfold wordMark
  rw [Finset.expect_comm]
  refine Eq.trans ?_ (Fintype.expect_const (ι := I) (1 : ℝ))
  refine Finset.expect_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (idealMark_mean (iInf_le p i))
  let T := ⨅ i, p i
  refine Fintype.expect_equiv (Equiv.addRight (Ideal.Quotient.mk T x)) _ _ fun z => ?_
  change _ = idealMark (iInf_le p i) (z + Ideal.Quotient.mk T x)
  rw [← idealMark_mk (iInf_le p i) (Quotient.out z + x), map_add, Ideal.Quotient.mk_out]

/-- The discrepancy for the averaged weight is exactly the double
average to which the shifted ideal deletion estimate applies. -/
theorem word_deletion_identity (B : Finset (𝓞 K)) (p : I → Ideal (𝓞 K))
    (z : 𝓞 K ⧸ (⨅ i, p i)) (A : 𝓞 K → ℂ) :
    (𝔼 x ∈ B, ((wordMark p z x - 1 : ℝ) : ℂ) * A x) =
      𝔼 i : I, 𝔼 x : ↥B,
        (((if Quotient.out z + x.val ∈ p i then (Ideal.absNorm (p i) : ℝ) else 0)
          - 1 : ℝ) : ℂ) * A x.val := by
  have hB (g : 𝓞 K → ℂ) : (𝔼 x ∈ B, g x) = 𝔼 x : ↥B, g x.val := by
    rw [Finset.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      Finset.sum_coe_sort B g, Fintype.card_coe]
  have hc (a : I → ℝ) : ((𝔼 i, a i : ℝ) : ℂ) = 𝔼 i, (a i : ℂ) := by
    simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_natCast]
  rw [hB, Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  simp only [wordMark, Complex.ofReal_sub, Complex.ofReal_one, hc, ← Finset.expect_mul,
    Finset.expect_sub_distrib, Fintype.expect_const]

theorem adaptive_word_deletion (e : Coordinates K) (H : ℕ)
    (p : I → Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ (⨅ i, p i))] [Fintype J]
    (A : J → 𝓞 K → ℂ) (pick : (𝓞 K ⧸ (⨅ i, p i)) → J) :
    (𝔼 z, ‖𝔼 x ∈ cube e H, ((wordMark p z x - 1 : ℝ) : ℂ) * A (pick z) x‖) ≤
      deletionAt e H p (fun j _ x => A j x.val) := by
  refine Finset.expect_le_expect fun z _ => ?_
  rw [word_deletion_identity]
  exact le_ciSup (f := fun j : J => ‖𝔼 i : I, 𝔼 x : ↥(cube e H),
    (((if Quotient.out z + x.val ∈ p i then (Ideal.absNorm (p i) : ℝ) else 0)
      - 1 : ℝ) : ℂ) * A j x.val‖) (Set.finite_range _).bddAbove (pick z)

private theorem mean_sqrt_product {Z : Type} [Fintype Z] (m v : Z → ℝ)
    (hm : ∀ z, 0 ≤ m z) (hv : ∀ z, 0 ≤ v z) (hmass : (𝔼 z, m z) = 1) :
    (𝔼 z, Real.sqrt (m z) * Real.sqrt (v z)) ≤ Real.sqrt (𝔼 z, v z) := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun z => Real.sqrt (m z)) (fun z => Real.sqrt (v z))
  have h₁ (z) : Real.sqrt (m z) ^ 2 = m z := Real.sq_sqrt (hm z)
  have h₂ (z) : Real.sqrt (v z) ^ 2 = v z := Real.sq_sqrt (hv z)
  simp only [h₁, h₂, hmass, one_mul] at h
  have hn : 0 ≤ 𝔼 z, Real.sqrt (m z) * Real.sqrt (v z) :=
    Finset.expect_nonneg fun _ _ => by positivity
  simpa only [Real.sqrt_sq hn] using Real.sqrt_le_sqrt h

/-- Inverse detection is used only on deterministic dictionary entries.
After this choice, the estimate holds for every residue-dependent selection
and every array of exterior means. The array passed to deletion is bounded
by one and has exactly the original dictionary as its index set. -/
theorem word_dictionary_bound (e : Coordinates K) (H s : ℕ) (hH : 0 < H)
    (p : I → Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ (⨅ i, p i))] [Fintype J]
    (f : J → 𝓞 K → ℝ) (hf : ∀ j x, |f j x| ≤ 1) (T : Set (𝓞 K → ℂ))
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hdet : ∀ j, ∃ ψ ∈ T, (∀ x, ‖ψ x‖ ≤ 1) ∧
      (η ≤ boxUniformity (cube e H) s (f j) →
        δ ≤ ‖𝔼 x ∈ cube e H, (f j x : ℂ) * ψ x‖)) :
    ∃ ψ : J → 𝓞 K → ℂ, (∀ j, ψ j ∈ T) ∧
      (∀ j x, ‖(f j x : ℂ) * ψ j x‖ ≤ 1) ∧
      ∀ (pick : (𝓞 K ⧸ (⨅ i, p i)) → J) (F : (𝓞 K ⧸ (⨅ i, p i)) → 𝓞 K → ℝ),
        (𝔼 z, boxUniformity (cube e H) s (f (pick z))) ≤ η +
          (deletionAt e H p (fun j _ x => (f j x.val : ℂ) * ψ j x.val) +
            (𝔼 z, ‖𝔼 x ∈ cube e H, (wordMark p z x : ℂ) *
              ((F z x : ℂ) * ψ (pick z) x)‖) +
            Real.sqrt (𝔼 z, 𝔼 x ∈ cube e H, wordMark p z x *
              (f (pick z) x + F z x) ^ 2)) / δ := by
  choose ψ hmem hu hd using hdet
  refine ⟨ψ, hmem, ?_, ?_⟩
  · intro j x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf j x)).trans (hu j x)
  intro pick F
  let B := cube e H
  let m (z : 𝓞 K ⧸ (⨅ i, p i)) := 𝔼 x ∈ B, wordMark p z x
  let v (z : 𝓞 K ⧸ (⨅ i, p i)) :=
    𝔼 x ∈ B, wordMark p z x * (f (pick z) x + F z x) ^ 2
  have hm (z) : 0 ≤ m z := Finset.expect_nonneg fun x _ => wordMark_nonneg p z x
  have hv (z) : 0 ≤ v z := Finset.expect_nonneg fun x _ =>
    mul_nonneg (wordMark_nonneg p z x) (sq_nonneg _)
  have hmass : (𝔼 z, m z) = 1 := by
    have hB : B.Nonempty := Finset.card_pos.mp (by unfold B; rw [card_cube]; positivity)
    unfold m
    rw [Finset.expect_comm]
    simp only [wordMark_mean, Finset.expect_const hB]
  have h := Finset.expect_le_expect (s := Finset.univ) fun z _ =>
    marked_word_bound B s (f (pick z)) (F z) (wordMark p z) (ψ (pick z))
      (hf (pick z)) (wordMark_nonneg p z) (hu (pick z)) hη hδ (hd (pick z))
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.expect_div,
    Finset.expect_add_distrib, Finset.expect_add_distrib] at h
  refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hδ.le))
  exact add_le_add (add_le_add
    (adaptive_word_deletion e H p (fun j x => (f j x : ℂ) * ψ j x) pick) le_rfl)
    (mean_sqrt_product m v hm hv hmass)

end SarnakK
