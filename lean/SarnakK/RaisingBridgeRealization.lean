module

public import SarnakK.RaisingBridgeTransport

/-!
# Sparse words are the prime pushes on the sampled grid

A decoder only needs to match the rounded test on its own residue
class. Off this class both sparse words vanish. The same residue
indicator also realizes the pushed pullback of the comparison test.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {X V : Type} [Fintype X] [Fintype V]
    {P : Finset (𝓞 K)} {R L : ↥P → Type} [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]
    (F : LabelData X R L) {s δ : ℝ} (G : HarmonicGrid K V F.p s δ)
    {H : ℝ} (W : RowWords V R L H) (D : 𝓞 K → ℂ)

structure RowRealization : Prop where
  weights : ∀ d, F.w d = primeWeight P d.val
  size : ∀ d, (Fintype.card (R d) : ℝ) = OrdinaryLaw.mass d.val
  class_iff : ∀ x d v, W.q d v = F.b d x ↔ d.val ∣ G.site x v
  decode : ∀ x d v, d.val ∣ G.site x v →
    W.decode d (F.label d x) v = -D (quotient d.val (G.site x v))
  cover : ∀ d : ↥P, G.covers (primePush d.val D)

variable {F G W D}

omit [∀ d, Fintype (L d)] in
theorem RowRealization.raw (h : RowRealization F G W D) (x : X) (d : ↥P) :
    G.read (primePush d.val D) x = W.raw F x d := by
  funext v
  by_cases hd : d.val ∣ G.site x v
  · rw [HarmonicGrid.read,primePush,ite_eq_left hd,RowWords.raw,RowWords.word,
      h.decode x d v hd]
    simp only [LabelData.label,rowMark,ite_eq_left ((h.class_iff x d v).mpr hd),h.size,smul_neg]
  simp only [HarmonicGrid.read,primePush,RowWords.raw,RowWords.word,rowMark,
    LabelData.label,h.class_iff,hd,ite_false,zero_smul]

omit [∀ d, Fintype (L d)] in
theorem RowRealization.marked (h : RowRealization F G W D)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (b : 𝓞 K → ℂ) (x : X) (d : ↥P) :
    G.read (primePush d.val (primePull d.val b)) x = W.marked F (G.read b) x d := by
  funext v
  by_cases hd : d.val ∣ G.site x v
  · have he := (h.class_iff x d v).mpr hd
    obtain ⟨m,hm⟩ := hd
    rw [HarmonicGrid.read,hm,primePush_mul (prime_sign (hp d.val d.property)).1,primePull]
    simp only [RowWords.marked,RowWords.mark,LabelData.label,rowMark,ite_eq_left he,
      HarmonicGrid.read,h.size,hm,smul_neg,neg_neg]
  simp only [HarmonicGrid.read,primePush,RowWords.marked,RowWords.mark,
    LabelData.label,rowMark,h.class_iff,hd,ite_false,zero_smul]

omit [∀ d, Fintype (L d)] in
theorem RowRealization.mark_cap (h : RowRealization F G W D) (x : X) (d : ↥P) (v : V) :
    rowMark W.q d (F.b d x) v ≤ OrdinaryLaw.mass d.val := by
  rw [← h.size,rowMark]
  split
  · exact le_rfl
  positivity

omit [∀ d, Fintype (L d)] in
theorem RowRealization.raw_bound (h : RowRealization F G W D) {B : ℝ}
    (hB : ∀ d : ↥P, OrdinaryLaw.mass d.val * H ≤ B) (d : ↥P) (x : X) (v : V) :
    ‖G.read (primePush d.val D) x v‖ ≤ B := by
  rw [h.raw]
  have hH := (norm_nonneg _).trans (W.bound d (F.label d x) v)
  exact (W.word_bound d (F.label d x) v).trans
    ((mul_le_mul_of_nonneg_right (h.mark_cap x d v) hH).trans (hB d))

omit [∀ d, Fintype (L d)] in
theorem RowRealization.mark_bound (h : RowRealization F G W D) {B : ℝ}
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hB : ∀ d : ↥P, OrdinaryLaw.mass d.val * H ≤ B)
    (b : 𝓞 K → ℂ) (hb : ∀ n, ‖b n‖ ≤ H) (d : ↥P) (x : X) (v : V) :
    ‖G.read (primePush d.val (primePull d.val b)) x v‖ ≤ B := by
  rw [h.marked hp,RowWords.marked,RowWords.mark,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (rowMark_nonneg _ _ _ _)]
  exact (mul_le_mul (h.mark_cap x d v) (hb _) (norm_nonneg _) (Nat.cast_nonneg _)).trans (hB d)

end SarnakK.PrimeTransfer
