module

public import SarnakK.LawEntropyWeight
public import SarnakK.LawEntropyGeometry
public import SarnakK.IdealPair

/-!
# Factoring a row into a single hit and the remaining mark

The row modulus is the product of the selected prime ideals. The
unselected labels in each slot see a unit under multiplication by a
generator of this product. In particular the remaining mark is the
same before and after dilation.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open scoped NumberField BigOperators Classical

variable {K S : Type} [Field K] [NumberField K] [Fintype S]
    {I : S → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (q : Ideal (𝓞 K)) (p : (Σ s, I s) → Ideal (𝓞 K))
    [∀ l, Fintype (𝓞 K ⧸ p l)]
    (hc : ∀ l, IsCoprime q (p l)) (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (d : ∀ s, I s)

def remainingMark (z : ∀ l, 𝓞 K ⧸ p l) : ℝ :=
  ∏ s, U (fun i => (0 : 𝓞 K ⧸ p ⟨s,i⟩)) (d s) (fun i => z ⟨s,i⟩)

def rowClass : (𝓞 K ⧸ (q ⊓ ⨅ l, p l)) →+* (𝓞 K ⧸ rowModulus p d) :=
  Ideal.Quotient.factor (inf_le_right.trans
    (le_iInf (fun s => iInf_le p ⟨s,d s⟩)))

def rowMark (z : 𝓞 K ⧸ rowModulus p d) : ℝ :=
  if z = 0 then Ideal.absNorm (rowModulus p d) else 0

include hp in
omit [NumberField K] in
theorem remainingMark_dilate {a : 𝓞 K} (ha : Ideal.span {a} = rowModulus p d)
    (z : ∀ l, 𝓞 K ⧸ p l) :
    remainingMark p d (fun l => Ideal.Quotient.mk (p l) a * z l) = remainingMark p d z := by
  refine Finset.prod_congr rfl fun s _ => ?_
  refine U_coprime (fun i => p ⟨s,i⟩) (d s) a (fun i => z ⟨s,i⟩) ?_
  intro i hi
  rw [ha]
  exact rowModulus_extra p hp d s i hi.symm

include hp in
omit [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)] in
theorem product_hits (a : 𝓞 K) :
    (∏ s, hit (fun i => (0 : 𝓞 K ⧸ p ⟨s,i⟩)) (d s) (Ideal.Quotient.mk _ a)) =
      rowMark p d (Ideal.Quotient.mk _ a) := by
  have he : a ∈ rowModulus p d ↔ ∀ s, a ∈ p ⟨s,d s⟩ := Ideal.mem_iInf
  unfold rowMark
  rw [Ideal.Quotient.eq_zero_iff_mem,he]
  split
  · rename_i h
    rw [rowModulus_product p hp d,map_prod,Nat.cast_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [hit,ite_eq_left (Ideal.Quotient.eq_zero_iff_mem.mpr (h s)),ideal_quotient_card]
  · rename_i h
    obtain ⟨s,hs⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    rw [hit,ite_eq_right (fun h => hs (Ideal.Quotient.eq_zero_iff_mem.mp h))]

theorem stageRaw_factor (W : (𝓞 K ⧸ q) → ℝ) (r : 𝓞 K ⧸ (q ⊓ ⨅ l, p l)) :
    let b := IdealLaw.crt q p hc hp r
    stageRaw q p W b.1 b.2 d =
      W b.1 * rowMark p d (rowClass q p d r) * remainingMark p d b.2 := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
  intro b
  unfold stageRaw
  simp only [first,Finset.prod_mul_distrib,← mul_assoc]
  change W b.1 * (∏ s, hit (fun i => (0 : 𝓞 K ⧸ p ⟨s,i⟩)) (d s)
    (Ideal.Quotient.mk _ a)) * remainingMark p d b.2 = _
  rw [product_hits p hp d a]
  rfl

def rowTailWeight (W : (𝓞 K ⧸ q) → ℝ) (r : 𝓞 K ⧸ (q ⊓ ⨅ l, p l)) : ℝ :=
  let b := IdealLaw.crt q p hc hp r
  W b.1 * remainingMark p d b.2

omit [NumberField K] in
theorem rowTailWeight_dilate (W : (𝓞 K ⧸ q) → ℝ)
    (hu : ∀ t, IsUnit t → ∀ b, W (t * b) = W b)
    {a : 𝓞 K} (ha : Ideal.span {a} = rowModulus p d)
    (r : 𝓞 K ⧸ (q ⊓ ⨅ l, p l)) :
    rowTailWeight q p hc hp d W (Ideal.Quotient.mk _ a * r) =
      rowTailWeight q p hc hp d W r := by
  have hcop : IsCoprime (Ideal.span {a}) q := by
    rw [ha]
    exact (IdealLaw.coprime_all q (fun s => p ⟨s,d s⟩) (fun s => hc ⟨s,d s⟩)).symm
  have ht : IsUnit (Ideal.Quotient.mk q a) := by
    obtain ⟨x,hx,y,hy,h⟩ := Ideal.isCoprime_iff_exists.mp hcop
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hx
    have he := congrArg (Ideal.Quotient.mk q) h
    rw [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hy,add_zero,map_one] at he
    exact isUnit_iff_exists_inv.mpr ⟨_,he⟩
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective r
  simp only [← map_mul,rowTailWeight,IdealLaw.crt_mk]
  simp only [map_mul,hu _ ht]
  exact congrArg (W (Ideal.Quotient.mk q x) * ·)
    (remainingMark_dilate p hp d ha (fun l => Ideal.Quotient.mk (p l) x))

variable [DecidableEq S]

theorem combinedWeight_rows (W : (𝓞 K ⧸ q) → ℝ) (r : 𝓞 K ⧸ (q ⊓ ⨅ l, p l)) :
    let b := IdealLaw.crt q p hc hp r
    (𝔼 d, W b.1 * rowMark p d (rowClass q p d r) * remainingMark p d b.2) =
      combinedWeight q p hc hp W r := by
  intro b
  refine Eq.trans ?_ (stageRaw_mean q p W b.1 b.2)
  exact Finset.expect_congr rfl fun d _ => (stageRaw_factor q p hc hp d W r).symm

end SarnakK.CellLaw
