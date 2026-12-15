module

public import SarnakK.ProductAverage

/-!
# Conditional law of ideal residue marks

Fixing the public residue mod `q` leaves a uniform product of the new
residues. Coprimality here concerns the ideals themselves. In particular,
two different prime ideals above one rational prime may both occur.
All averages are exact on a complete period. The test can inspect the
entire residue vector before choosing a record.
-/

@[expose] public section
noncomputable section
namespace SarnakK.IdealLaw
open scoped BigOperators Classical

variable {R I : Type} [CommRing R] [Fintype I]
  (q : Ideal R) (p : I → Ideal R)
  (hq : ∀ i, IsCoprime q (p i))
  (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))

include hq in
private theorem coprime_all : IsCoprime q (⨅ i, p i) := by
  simpa using Ideal.isCoprime_biInf (I := q) (J := p) (s := Finset.univ)
    (fun i _ => hq i)

include hq hp in
theorem level_eq_product : (q ⊓ ⨅ i, p i) = q * ∏ i, p i := by
  have h : ∏ i, p i = ⨅ i, p i := by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := p) (s := Finset.univ)
      (fun _i _ _j _ hij => hp hij)
  rw [h, Ideal.mul_eq_inf_of_isCoprime (coprime_all q p hq)]

/-- Separate the public coordinate from all the new labels. -/
def crt : (R ⧸ (q ⊓ ⨅ i, p i)) ≃ (R ⧸ q) × (∀ i, R ⧸ p i) :=
  (Ideal.quotientInfEquivQuotientProd q _ (coprime_all q p hq)).toEquiv.trans
    (Equiv.prodCongr (Equiv.refl _) (Ideal.quotientInfRingEquivPiQuotient p hp).toEquiv)

@[simp]
theorem crt_mk (x : R) :
    crt q p hq hp (Ideal.Quotient.mk _ x) =
      (Ideal.Quotient.mk q x, fun i => Ideal.Quotient.mk (p i) x) := rfl

/-- The slice above any fixed public class contains each label vector once. -/
def fiberEquiv (a : R ⧸ q) :
    {x // (crt q p hq hp x).1 = a} ≃ (∀ i, R ⧸ p i) where
  toFun x := (crt q p hq hp x.val).2
  invFun z := ⟨(crt q p hq hp).symm (a, z), by simp⟩
  left_inv x := by
    apply Subtype.ext
    apply (crt q p hq hp).injective
    change crt q p hq hp ((crt q p hq hp).symm (a, (crt q p hq hp x.val).2)) = _
    rw [Equiv.apply_symm_apply]
    exact Prod.ext x.property.symm rfl
  right_inv z := by
    change (crt q p hq hp ((crt q p hq hp).symm (a, z))).2 = z
    rw [Equiv.apply_symm_apply]

variable [DecidableEq I] [∀ i, Fintype (R ⧸ p i)] [Fintype (R ⧸ (q ⊓ ⨅ i, p i))]

theorem fiberMean (a : R ⧸ q) (F : (∀ i, R ⧸ p i) → ℝ) :
    (𝔼 x : {x // (crt q p hq hp x).1 = a}, F (crt q p hq hp x.val).2) = 𝔼 z, F z :=
  Fintype.expect_equiv (fiberEquiv q p hq hp a) _ _ (fun _ => rfl)

theorem fiberProduct (a : R ⧸ q) (f : ∀ i, R ⧸ p i → ℝ) :
    (𝔼 x : {x // (crt q p hq hp x).1 = a}, ∏ i, f i ((crt q p hq hp x.val).2 i)) =
      ∏ i, 𝔼 y, f i y :=
  (fiberMean q p hq hp a (fun z => ∏ i, f i (z i))).trans (expect_prod_coords f)

variable [Fintype (R ⧸ q)]

theorem joint (F : (R ⧸ q) → (∀ i, R ⧸ p i) → ℝ) :
    (𝔼 x, F (crt q p hq hp x).1 (crt q p hq hp x).2) = 𝔼 a, 𝔼 z, F a z := by
  calc
    _ = 𝔼 y : (R ⧸ q) × (∀ i, R ⧸ p i), F y.1 y.2 :=
      Fintype.expect_equiv (crt q p hq hp) _ _ (fun _ => rfl)
    _ = _ := by rw [← Finset.univ_product_univ, Finset.expect_product]

/-- Indicator version, with the probability of the public class divided out. -/
theorem conditional (a : R ⧸ q) (F : (∀ i, R ⧸ p i) → ℝ) :
    (Fintype.card (R ⧸ q) : ℝ) *
      (𝔼 x, if (crt q p hq hp x).1 = a then F (crt q p hq hp x).2 else 0) =
      𝔼 z, F z := by
  have hn : (Fintype.card (R ⧸ q) : ℝ) ≠ 0 := by positivity
  rw [joint q p hq hp (fun b z => if b = a then F z else 0)]
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_eq_single a]
  · simp only [if_pos rfl]
    rw [mul_comm, div_mul_cancel₀ _ hn]
  · intro b hb
    simp [hb]

end SarnakK.IdealLaw
