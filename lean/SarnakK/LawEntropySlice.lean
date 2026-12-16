module

public import SarnakK.LawEntropySchedule

/-!
# Restricting a word to an inner time window and a smaller set of sites

The top word is used on a cube inside the terminal block, and the
previous word is used on the original sites with a smaller time window.
Both operations preserve the dictionary budget. The loss changes by
at most the product of the two normalization ratios.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

theorem mean_subsites {V J : Type} [Fintype V] [Fintype J] [Nonempty J]
    (ι : V → J) (hι : Function.Injective ι) (F : V → ℝ) (G : J → ℝ)
    (hg : ∀ i, 0 ≤ G i) (h : ∀ x, F x ≤ G (ι x)) :
    (𝔼 x, F x) ≤ ((Fintype.card J : ℝ) / Fintype.card V) * 𝔼 i, G i := by
  have hj : (Fintype.card J : ℝ) ≠ 0 := by positivity
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,div_mul_eq_mul_div,
    mul_div_cancel₀ _ hj]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine le_trans (Finset.sum_le_sum fun x _ => h x) ?_
  rw [← Finset.sum_image hι.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hg _)

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}

structure EntropySlice (A : EntropyState e R U) (η : ℝ) where
  inner : EntropyWindow e R U
  inside : inner.region ⊆ A.region
  index : inner.V → A.V
  site : ∀ x, inner.site x = A.site (index x)
  size : (inner.law.real Set.univ)⁻¹ * ((Fintype.card A.V : ℝ) / Fintype.card inner.V) ≤
    η * (A.law.real Set.univ)⁻¹

variable {A : EntropyState e R U} {η : ℝ} (B : EntropySlice A η)

theorem EntropySlice.injective : Function.Injective B.index := by
  intro x y h
  apply B.inner.injective
  rw [B.site x,B.site y,h]

def EntropySlice.state : EntropyState e R U where
  toEntropyWindow := B.inner
  q := A.q
  ne := A.ne
  W := A.W
  cap := A.cap
  budget := A.budget
  nonneg := A.nonneg
  bound := A.bound
  mean := A.mean
  invariant := A.invariant

def EntropySlice.word (w : EntropyWord A) : EntropyWord B.state := by
  let f := fun a : A.V → ℝ => fun x => a (B.index x)
  have hn := w.nonempty.image f
  refine ⟨w.words.image f,hn,?_,?_,fun y => f (w.pick y),
    measurable_pi_iff.mpr fun i => (measurable_pi_apply (B.index i)).comp w.measurable,
    fun y => Finset.mem_image_of_mem f (w.mem y)⟩
  · have hpos := Finset.card_pos.mpr hn
    have hle : ((w.words.image f).card : ℝ) ≤ w.words.card := Nat.cast_le.mpr Finset.card_image_le
    exact (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2))).trans w.cost
  intro a ha x
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  exact w.bound b hb (B.index x)

set_option maxHeartbeats 1600000 in
theorem EntropySlice.error (w : EntropyWord A) (hR : Tendsto R (U : Filter ℕ) atTop) :
    (B.word w).error ≤ η * w.error := by
  let _ := quotientAlphabet A.ne
  let F x := siteSquare e B.inner.law A.ne A.W (B.inner.site x) (fun y => w.pick y (B.index x))
  let G i := siteSquare e A.law A.ne A.W (A.site i) (fun y => w.pick y i)
  have hm (i) : Measurable fun y => w.pick y i := (measurable_pi_apply i).comp w.measurable
  have hb (i) : ∀ y, |w.pick y i| ≤ 1 := fun y => w.bound _ (w.mem y) _
  have hi (x) : Integrable (F x) B.inner.law :=
    siteSquare_integrable e B.inner.law A.ne A.W _ _ (hm _) (hb _)
  have hj (i) : Integrable (G i) A.law :=
    siteSquare_integrable e A.law A.ne A.W _ _ (hm _) (hb _)
  have hg (i) : 0 ≤ ∫ y, G i y ∂A.law :=
    integral_nonneg fun _ => mul_nonneg (A.nonneg _) (sq_nonneg _)
  have he (x) : (∫ y, F x y ∂B.inner.law) ≤ ∫ y, G (B.index x) y ∂A.law := by
    unfold F G
    rw [B.site x]
    exact B.inner.sampled.siteSquare_mono A.bounded B.inside B.inner.boundary hR A.sampled
      A.ne A.W A.nonneg _ _ (hm _) (hb _)
  have he' := mean_subsites B.index B.injective _ _ hg he
  change (∫ y, 𝔼 x, F x y ∂unitMass B.inner.law) ≤ η * ∫ y, 𝔼 i, G i y ∂unitMass A.law
  rw [unitMass_integral,unitMass_integral,integral_rows F hi,integral_rows G hj]
  refine (mul_le_mul_of_nonneg_left he' (inv_nonneg.mpr measureReal_nonneg)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right B.size (Finset.expect_nonneg fun i _ => hg i)

theorem EntropyHistory.Fits.on_slices {H : EntropyHistory e R U} {b : ℝ} (h : H.Fits b)
    (hR : Tendsto R (U : Filter ℕ) atTop) (hη : 0 ≤ η)
    (C : ∀ i, EntropySlice (H.state i) η) :
    ∃ g : ∀ i, EntropyWord (C i).state, ∑ i, H.prob i * (g i).error ≤ η * b^2 := by
  obtain ⟨w,hw⟩ := h
  refine ⟨fun i => (C i).word (w i),?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mp hw).2 hη)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((C i).error (w i) hR) (H.nonneg i)

end SarnakK.OrdinaryLaw
