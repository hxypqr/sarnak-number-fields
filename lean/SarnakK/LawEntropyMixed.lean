module

public import SarnakK.LawEntropyRowCost
public import SarnakK.LawEntropyNested
public import SarnakK.LawEntropyAllMark
public import SarnakK.LawEntropyBands

/-!
# Both lower-row tests averaged over a common suffix

The larger top-prime alphabet records each distinct prime just once.
The map from a band's indices into that alphabet may vary with the
suffix. All four auxiliary factors can be removed at the price of two
variance estimates, one for the suffix slots and one for the band.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

def mixedCost (η d δ upper lower : ℝ) : ℝ :=
  RecordFit.wordCost upper (η * (lower + 4 * Real.sqrt d)) (η * (lower + 4 * Real.sqrt δ))
    (η * (lower + 4 * Real.sqrt d)) (η * (2 * (lower + 4 * Real.sqrt δ)))

variable {K V S L : Type} [Field K] [NumberField K] [Fintype V] [Nonempty V]
    [Fintype S] [DecidableEq S] {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    [∀ s j, Nontrivial (I s j)] [Fintype L] [DecidableEq L]
    {T : (∀ s, J s) → Type} [∀ b, Fintype (T b)] [∀ b, Nonempty (T b)]
    {q : Ideal (𝓞 K)} [Fintype (𝓞 K ⧸ q)]
    (p : Labels J I → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]
    [∀ l, Nontrivial (𝓞 K ⧸ p l)] (P : L → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ P l)]
    {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {ρ : Measure (TimedOrbit K)} [IsFiniteMeasure ρ]

set_option maxHeartbeats 5000000 in
theorem TimedSamples.mixed_rows (h : TimedSamples e Ω R l ρ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) ρ ρ) (hρ : 0 < ρ.real Set.univ)
    (hq : q ≠ ⊥) (hn : ∀ i, p i ≠ ⊥) (hN : ∀ i, P i ≠ ⊥)
    (hc : ∀ i, IsCoprime q (p i)) (hC : ∀ i, IsCoprime q (P i))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hP : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (x : ∀ s, J s → ℝ) (v : S → ℝ)
    (hv : ∀ s, 0 < v s) (hx : ∀ s j, 0 < x s j)
    (hm : ∀ s, v s ≤ ∑ j, cellMass (I s) (x s) j)
    (hl : ∀ s j i, x s j ≤ (Ideal.absNorm (p ⟨s,⟨j,i⟩⟩) : ℝ))
    (hi : ∀ s j i, (Ideal.absNorm (p ⟨s,⟨j,i⟩⟩) : ℝ) ≤ 2 * x s j)
    (hcell : ∀ s j, cellMass (I s) (x s) j ≤ (v s)⁻¹)
    (hsmall : ∑ s, (v s)⁻¹ ≤ 1/12)
    (f : ∀ b, T b → L) {δ : ℝ}
    (hδ : ∀ i, bandAtom (tupleWeight I x) f i * Ideal.absNorm (P i) ≤ δ)
    (W : (𝓞 K ⧸ q) → ℝ) (hw : ∀ b, 0 ≤ W b) (ht : (𝔼 b, W b) ≤ 1)
    (u : V → 𝓞 K) (g : TimedOrbit K → V → ℝ) (hg : Measurable g) (hb : ∀ y i, |g y i| ≤ 1)
    {η : ℝ} (hη : 0 ≤ η) (upper : (∀ s, J s) → ℝ) :
    ∑ b, tupleWeight I x b * rowWordCost e ρ hq (chosenIdeals p b) (fun i => P (f b i))
      (fun i => hn (chooseLabel b i)) (fun i => hN (f b i)) W u g η (upper b) ≤
    mixedCost η (12 * ∑ s, (v s)⁻¹) δ (∑ b, tupleWeight I x b * upper b)
      (wordError e ρ q hq W u g) := by
  let α := tupleWeight I x
  obtain ⟨hmass,hpos⟩ := tupleWeight_law (I := I) x hx fun s => (hv s).trans_le (hm s)
  let r := fun i => (0 : 𝓞 K ⧸ p i)
  let M (k : Bool) := newMark (Q := fun i => 𝓞 K ⧸ p i) (fun _ => k) x
    (fun s j i => r ⟨s,⟨j,i⟩⟩)
  have hM (k : Bool) : (𝔼 z, (M k z - 1)^2) ≤ 12 * ∑ s, (v s)⁻¹ := by
    refine newMark_bound (Q := fun i => 𝓞 K ⧸ p i) (fun _ => k) x
      (fun s j i => r ⟨s,⟨j,i⟩⟩) v hv hx hm ?_ ?_ (fun s _ => hcell s) hsmall
    · intro s j i
      rw [ideal_quotient_card]
      exact hl s j i
    · intro s j i
      rw [ideal_quotient_card]
      exact hi s j i
  let t := fun i => (0 : 𝓞 K ⧸ P i)
  let N := RecordFit.mixture (bandAtom α f) t
  have hN' : (𝔼 z, (N z - 1)^2) ≤ δ := by
    refine bandAtom_variance α f t hmass hpos ?_
    intro i
    rw [ideal_quotient_card]
    exact hδ i
  let G (z) := (1 + N z) / 2
  have hG : (𝔼 z, (G z - 1)^2) ≤ δ := by
    refine le_trans (Finset.expect_le_expect fun z _ => ?_) hN'
    unfold G
    nlinarith only [sq_nonneg (N z - 1)]
  unfold rowWordCost mixedCost
  refine wordCost_sum _ _ _ _ _ _ le_rfl ?_ ?_ ?_ ?_
  · have h₁ := h.nested_extraError (D := fun b : (∀ s, J s) => ∀ s, I s (b s)) hs hρ hq hn hc hp W hw ht
      u g hg hb α (fun b d z => restMark (fun i => r (chooseLabel b i)) d
        (fun i => z (chooseLabel b i))) (M true) hη zero_le_one
      (fun z => by rw [one_mul]; exact (newMark_rest x r z).symm.le) (hM true)
    rw [one_mul] at h₁
    exact h₁
  · have h₂ := h.average_extraError hs hρ hq hN hC hP W hw ht u g hg hb α
      (fun b z => 𝔼 i, RecordFit.hit t (f b i) (z (f b i))) N zero_le_one
      (fun z => by rw [one_mul]; exact (bandAtom_mix α f t z).le) hN'
    rw [one_mul] at h₂
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₂ hη)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.expect_const,mul_left_comm]
    rfl
  · have h₃ := h.average_extraError hs hρ hq hn hc hp W hw ht u g hg hb α
      (fun b z => allMark (fun i => r (chooseLabel b i)) (fun i => z (chooseLabel b i)))
      (M false) zero_le_one
      (fun z => by rw [one_mul]; exact (newMark_all x r z).symm.le) (hM false)
    rw [one_mul] at h₃
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₃ hη)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.expect_const,mul_left_comm]
    rfl
  · refine h.nested_extraError (D := T) hs hρ hq hN hC hP W hw ht u g hg hb α
      (fun b i z => 1 + RecordFit.others
        (fun j : T b => RecordFit.hit t (f b j) (z (f b j))) i)
      G hη (by norm_num : (0:ℝ) ≤ 2) ?_ hG
    intro z
    exact (bandAtom_omit α f t hmass hpos z).trans_eq (by unfold G N; ring)

end SarnakK.OrdinaryLaw
