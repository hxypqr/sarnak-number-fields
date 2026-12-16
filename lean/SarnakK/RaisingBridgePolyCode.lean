module

public import SarnakK.RaisingBridgeNilSize

/-!
# Counting rational law polynomials of bounded height

Every exponent of a polynomial of degree at most s belongs to the
box from zero through s. Encoding the numerator and denominator on
this box gives a polynomial number of possibilities in the height.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open MvPolynomial
open scoped Classical

variable {ι : Type} [Fintype ι] {s D : ℕ}

abbrev PolyCode (ι : Type) (s D : ℕ) :=
  (ι → Fin (s+1)) → Fin (2*D+1) × Fin (D+1)

def readExponent (u : ι → Fin (s+1)) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (u i).val)

def PolySize.code {p : MvPolynomial ι ℚ} (h : PolySize s D p) : PolyCode ι s D :=
  fun u => ⟨⟨((p.coeff (readExponent u)).num + D).toNat,by
    have := h.num (readExponent u)
    omega⟩,⟨(p.coeff (readExponent u)).den,Nat.lt_succ_of_le (h.den _)⟩⟩

theorem PolySize.code_eq {p q : MvPolynomial ι ℚ} (hp : PolySize s D p)
    (hq : PolySize s D q) (he : hp.code = hq.code) : p = q := by
  ext m
  by_cases hm : m ∈ p.support ∨ m ∈ q.support
  · have hu (i) : m i ≤ s := by
      rcases hm with h|h
      · exact (monomial_le_degreeOf i h).trans ((degreeOf_le_totalDegree p i).trans hp.degree)
      · exact (monomial_le_degreeOf i h).trans ((degreeOf_le_totalDegree q i).trans hq.degree)
    let u (i : ι) : Fin (s+1) := ⟨m i,Nat.lt_succ_of_le (hu i)⟩
    have he' : readExponent u = m := by
      apply Finsupp.equivFunOnFinite.injective
      rw [readExponent,Equiv.apply_symm_apply]
      rfl
    have h₁ := congrArg (fun a => a.1.val) (congrFun he u)
    have h₂ := congrArg (fun a => a.2.val) (congrFun he u)
    simp only [code,he'] at h₁ h₂
    apply Rat.ext
    · have := hp.num m
      have := hq.num m
      omega
    exact h₂
  push Not at hm
  exact (not_ne_iff.mp (mt mem_support_iff.mpr hm.1)).trans
    (not_ne_iff.mp (mt mem_support_iff.mpr hm.2)).symm

def polyCodeExponent (ι : Type) [Fintype ι] (s : ℕ) :=
  5*((s+1)^Fintype.card ι)

theorem polyCode_card (ι : Type) [Fintype ι] [DecidableEq ι] (s : ℕ) (hD : 2 ≤ D) :
    Fintype.card (PolyCode ι s D) ≤ D^(polyCodeExponent ι s) := by
  have h₁ : D+1 ≤ D^2 := by nlinarith
  have h₂ : 2*D+1 ≤ D^3 := by
    nlinarith only [hD,h₁,Nat.mul_le_mul_right D h₁]
  simp only [PolyCode,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    polyCodeExponent,pow_mul]
  apply Nat.pow_le_pow_left
  exact (Nat.mul_le_mul h₂ h₁).trans_eq (pow_add D 3 2).symm

end SarnakK.PrimeTransfer
