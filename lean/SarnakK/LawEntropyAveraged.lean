module

public import SarnakK.LawEntropyReplacement
public import SarnakK.FiniteMixture

/-!
# The old squared error averaged over the fresh cells

The old loss is fixed before the new tuple of cells is sampled. Expand
the new mark as this mixture of row averages. The replacement then has
a cost uniform in the number of sites, rows and cells.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open MeasureTheory OrdinaryLaw
open scoped Classical BigOperators

variable {S : Type} [Fintype S] [DecidableEq S]
    {J : S → Type} [∀ s, Fintype (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    [∀ s j, Nontrivial (I s j)]
    {Q : Labels J I → Type} [∀ l, Fintype (Q l)] [∀ l, Nontrivial (Q l)]

def tupleWeight (I : ∀ s, J s → Type) [∀ s j, Fintype (I s j)]
    (x : ∀ s, J s → ℝ) (j : ∀ s, J s) :=
  ∏ s, slotWeights (I s) (x s) (j s)

def rowPenalty (r : ∀ s j i, Q ⟨s,⟨j,i⟩⟩)
    (j : ∀ s, J s) (z : ∀ l, Q l) : ℝ :=
  𝔼 d : (∀ s, I s (j s)), ∏ s, U (r s (j s)) (d s)
    (fun i => z ⟨s,⟨j s,i⟩⟩)

omit [∀ s j, Nontrivial (I s j)] [∀ l, Nontrivial (Q l)] in
theorem newMark_expansion (x : ∀ s, J s → ℝ)
    (r : ∀ s j i, Q ⟨s,⟨j,i⟩⟩) (z : ∀ l, Q l) :
    newMark (Q := Q) (fun _ => true) x r z =
      ∑ j, tupleWeight I x j * rowPenalty (Q := Q) r j z := by
  unfold newMark slot
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib,tupleWeight,rowPenalty]
  exact congrArg (_ * ·) (expect_prod_coords (Z := fun s => I s (j s))
    (fun s i => U (r s (j s)) i (fun a => z ⟨s,⟨j s,a⟩⟩))).symm

omit [∀ s j, Nontrivial (I s j)] [∀ s j, DecidableEq (I s j)] in
theorem tupleWeight_law (x : ∀ s, J s → ℝ) (hx : ∀ s j, 0 < x s j)
    (hm : ∀ s, 0 < ∑ j, cellMass (I s) (x s) j) :
    (∑ j, tupleWeight I x j) = 1 ∧ ∀ j, 0 ≤ tupleWeight I x j := by
  constructor
  · unfold tupleWeight
    rw [← Fintype.prod_sum (fun s j => slotWeights (I s) (x s) j)]
    exact Finset.prod_eq_one fun s _ => by
      rw [show (∑ j, slotWeights (I s) (x s) j) =
        (∑ j, cellMass (I s) (x s) j) / (∑ j, cellMass (I s) (x s) j) from
        (Finset.sum_div _ _ _).symm,div_self (hm s).ne']
  · exact fun j => Finset.prod_nonneg fun s _ =>
      div_nonneg (div_nonneg (Nat.cast_nonneg _) (hx s (j s)).le) (hm s).le

variable [∀ s, DecidableEq (J s)] [∀ l, AddGroup (Q l)]

theorem rowPenalty_moment (x : ∀ s, J s → ℝ) (r : ∀ s j i, Q ⟨s,⟨j,i⟩⟩)
    (v : S → ℝ) (hv : ∀ s, 0 < v s) (hx : ∀ s j, 0 < x s j)
    (hm : ∀ s, v s ≤ ∑ j, cellMass (I s) (x s) j)
    (hl : ∀ s j i, x s j ≤ (Fintype.card (Q ⟨s,⟨j,i⟩⟩) : ℝ))
    (hi : ∀ s j i, (Fintype.card (Q ⟨s,⟨j,i⟩⟩) : ℝ) ≤ 2 * x s j)
    (hc : ∀ s j, cellMass (I s) (x s) j ≤ (v s)⁻¹)
    (hsmall : ∑ s, (v s)⁻¹ ≤ 1/12) (t : ∀ l, Q l) :
    (𝔼 z, ((∑ j, tupleWeight I x j * rowPenalty (Q := Q) r j (z + t)) - 1)^2) ≤
      12 * ∑ s, (v s)⁻¹ := by
  have h := newMark_bound (Q := Q) (fun _ => true) x r v hv hx hm hl hi
    (fun s _ => hc s) hsmall
  refine le_trans (le_of_eq (Fintype.expect_equiv (Equiv.addRight t) _ _ ?_)) h
  intro z
  rw [newMark_expansion]
  rfl

variable {Ω V T Z A : Type} [MeasurableSpace Ω] [Fintype V] [Nonempty V]
    [Fintype T] [Fintype Z] [Nonempty Z] [Fintype A]

theorem replace_mixture (μ : Measure Ω) (u : Ω → T) (z : Ω → Z)
    (hj : ∀ f : T → Z → ℝ, Integrable (fun y => f (u y) (z y)) μ ∧
      (∫ y, f (u y) (z y) ∂μ) = 𝔼 b, 𝔼 x, f b x)
    (w : V → T → ℝ) (hw : ∀ i b, 0 ≤ w i b) (ht : ∀ i, (𝔼 b, w i b) ≤ 1)
    (p : A → ℝ) (g : V → A → Z → ℝ)
    {δ : ℝ} (hd : ∀ i, (𝔼 x, ((∑ a, p a * g i a x) - 1)^2) ≤ δ)
    (F : V → Ω → ℝ) (hf : ∀ i, AEStronglyMeasurable (F i) μ)
    (hb : ∀ i, ∀ᵐ y ∂μ, |F i y| ≤ 4) :
    ∑ a, p a * (∫ y, 𝔼 i, w i (u y) * g i a (z y) * F i y ∂μ) ≤
      (∫ y, 𝔼 i, w i (u y) * F i y ∂μ) + 4 * Real.sqrt δ := by
  let G (i : V) (x : Z) := ∑ a, p a * g i a x
  have h (i : V) := replace_public_loss μ u z hj (w i) (hw i) (ht i) (G i)
    (hd i) (F i) (hf i) (hb i)
  have hi (a : A) (i : V) : Integrable (fun y => w i (u y) * g i a (z y) * F i y) μ := by
    have hh := (hj (fun b x => w i b * g i a x)).1
    refine (hh.norm.mul_const 4).mono' (hh.aestronglyMeasurable.mul (hf i)) ?_
    filter_upwards [hb i] with y hy
    rw [norm_mul,Real.norm_eq_abs (F i y)]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  let H (a : A) (y : Ω) := 𝔼 i, w i (u y) * g i a (z y) * F i y
  have hi' (a : A) : Integrable (H a) μ := integrable_rows _ (hi a)
  have he (y : Ω) : ∑ a, p a * H a y = 𝔼 i, w i (u y) * G i (z y) * F i y := by
    simp only [H,G,Finset.mul_expect,Finset.expect_sum_comm,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.expect_congr rfl fun i _ => ?_
    ring
  change ∑ a, p a * (∫ y, H a y ∂μ) ≤ _
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ (f := fun a y => p a * H a y)
      (fun a _ => (hi' a).const_mul _)]
  simp only [he]
  rw [integral_rows _ (fun i => (h i).1),integral_rows _ (fun i => (h i).2.1)]
  refine (Finset.expect_le_expect (s := Finset.univ) (fun i _ =>
    sub_le_iff_le_add'.mp (abs_le.mp (h i).2.2).2)).trans_eq ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]

end SarnakK.CellLaw
