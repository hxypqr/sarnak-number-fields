module

public import SarnakK.LawEntropyMarginal
public import SarnakK.IdealLaw

/-!
# The next periodic weight

The previous period and all fresh labels combine into a single ideal.
The resulting weight on this quotient has the previous mean, a uniform
bound given by the slot bounds, and is invariant under multiplication
by quotient units whenever the previous weight had this property.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Fintype S] [DecidableEq S]
    {I : S → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    [∀ s, Nontrivial (I s)] (q : Ideal R) (p : (Σ s, I s) → Ideal R)
    [∀ l, Fintype (R ⧸ p l)] [∀ l, Nontrivial (R ⧸ p l)]
    (hc : ∀ l, IsCoprime q (p l)) (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (W : (R ⧸ q) → ℝ)

def batchMark (z : ∀ l, R ⧸ p l) : ℝ :=
  ∏ s, L (fun i => (0 : R ⧸ p ⟨s,i⟩)) (fun i => z ⟨s,i⟩)

def stageRaw (b : R ⧸ q) (z : ∀ l, R ⧸ p l) (d : ∀ s, I s) : ℝ :=
  W b * ∏ s, first (fun i => (0 : R ⧸ p ⟨s,i⟩)) (d s) (fun i => z ⟨s,i⟩)

def combinedWeight (r : R ⧸ (q ⊓ ⨅ l, p l)) : ℝ :=
  W (IdealLaw.crt q p hc hp r).1 * batchMark p (IdealLaw.crt q p hc hp r).2

omit [∀ s, Nontrivial (I s)] [∀ l, Nontrivial (R ⧸ p l)] in
theorem stageRaw_mean (b : R ⧸ q) (z : ∀ l, R ⧸ p l) :
    (𝔼 d, stageRaw q p W b z d) = W b * batchMark p z := by
  unfold stageRaw batchMark L
  rw [← Finset.mul_expect]
  exact congrArg (W b * ·) (expect_prod_coords (Z := I)
    (fun s i => first (fun j => (0 : R ⧸ p ⟨s,j⟩)) i (fun j => z ⟨s,j⟩)))

omit [DecidableEq S] [∀ s, Nontrivial (I s)] [∀ l, Nontrivial (R ⧸ p l)] in
theorem combinedWeight_add (r : R ⧸ (q ⊓ ⨅ l, p l)) (v : R) :
    combinedWeight q p hc hp W (r + Ideal.Quotient.mk _ v) =
      W ((IdealLaw.crt q p hc hp r).1 + Ideal.Quotient.mk q v) *
        batchMark p (fun l => (IdealLaw.crt q p hc hp r).2 l + Ideal.Quotient.mk (p l) v) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
  simp only [combinedWeight,← map_add,IdealLaw.crt_mk]

theorem batchMark_mean : (𝔼 z, batchMark p z) = 1 := by
  let a := fun s i => (0 : R ⧸ p ⟨s,i⟩)
  refine Eq.trans (Fintype.expect_equiv (slotEquiv (fun l => R ⧸ p l))
    _ (fun z => ∏ s, L (a s) (z s)) fun _ => rfl) ?_
  simpa only [Pi.zero_apply,add_zero] using stage_mean (Z := fun s i => R ⧸ p ⟨s,i⟩) a 0

theorem combinedWeight_mean [Fintype (R ⧸ q)] [Fintype (R ⧸ (q ⊓ ⨅ l, p l))] :
    (𝔼 r, combinedWeight q p hc hp W r) = 𝔼 b, W b := by
  refine (IdealLaw.joint q p hc hp (fun b z => W b * batchMark p z)).trans ?_
  simp only [← Finset.mul_expect,batchMark_mean,mul_one]

omit [DecidableEq S] [∀ s, Nontrivial (I s)] in
theorem combinedWeight_nonneg (hw : ∀ b, 0 ≤ W b) (r : R ⧸ (q ⊓ ⨅ l, p l)) :
    0 ≤ combinedWeight q p hc hp W r :=
  mul_nonneg (hw _) (Finset.prod_nonneg fun _ _ => L_nonneg _ _)

def weightCap (A : S → ℝ) (s : S) : ℝ :=
  (Real.exp (2 * ∑ i, (Fintype.card (R ⧸ p ⟨s,i⟩) : ℝ)⁻¹) * (A s)^2) /
    ((Fintype.card (I s) : ℝ) - 1) * 2 / Fintype.card (I s)

omit [DecidableEq S] in
theorem combinedWeight_bound {M : ℝ} (hM : 0 ≤ M) (hw : ∀ b, W b ≤ M)
    (A : S → ℝ) (ha : ∀ s i, (Fintype.card (R ⧸ p ⟨s,i⟩) : ℝ) ≤ A s)
    (r : R ⧸ (q ⊓ ⨅ l, p l)) :
    combinedWeight q p hc hp W r ≤ M * ∏ s, weightCap p A s :=
  mul_le_mul (hw _) (Finset.prod_le_prod₀ (fun _ _ => L_nonneg _ _)
    (fun s _ => L_cap _ _ (ha s))) (Finset.prod_nonneg fun _ _ => L_nonneg _ _) hM

omit [DecidableEq S] [∀ s, Nontrivial (I s)] [∀ l, Nontrivial (R ⧸ p l)] in
theorem batchMark_unit (t z : ∀ l, R ⧸ p l) (ht : ∀ l, IsUnit (t l)) :
    batchMark p (t * z) = batchMark p z := by
  refine Finset.prod_congr rfl fun s _ => Finset.expect_congr rfl fun i _ => ?_
  change first _ i (fun j => t ⟨s,j⟩ * z ⟨s,j⟩) = _
  rw [first,first,U_mul_invariance i (fun j => t ⟨s,j⟩) (fun j => z ⟨s,j⟩)
    (fun j _ => ht ⟨s,j⟩)]
  simp only [hit,(ht ⟨s,i⟩).mul_right_eq_zero]

omit [DecidableEq S] [∀ s, Nontrivial (I s)] [∀ l, Nontrivial (R ⧸ p l)] in
theorem combinedWeight_unit (hu : ∀ t, IsUnit t → ∀ b, W (t * b) = W b)
    (t : R ⧸ (q ⊓ ⨅ l, p l)) (ht : IsUnit t) (b : R ⧸ (q ⊓ ⨅ l, p l)) :
    combinedWeight q p hc hp W (t * b) = combinedWeight q p hc hp W b := by
  let f := Ideal.Quotient.factor (show q ⊓ ⨅ l, p l ≤ q from inf_le_left)
  let g (l) := Ideal.Quotient.factor
    (show q ⊓ ⨅ i, p i ≤ p l from inf_le_right.trans (iInf_le p l))
  have he (r : R ⧸ (q ⊓ ⨅ l, p l)) :
      combinedWeight q p hc hp W r = W (f r) * batchMark p (fun l => g l r) := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
    rfl
  simp only [he,map_mul,hu (f t) (ht.map f)]
  exact congrArg (W (f b) * ·) (batchMark_unit p (fun l => g l t) (fun l => g l b)
    (fun l => ht.map (g l)))

end SarnakK.CellLaw
