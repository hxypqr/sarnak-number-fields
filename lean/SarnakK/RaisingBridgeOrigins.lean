module

public import SarnakK.RaisingBridgeTiles
public import SarnakK.IdealPair

/-!
# A row origin chosen inside the upper block

A residue represented on the block is anchored at one actual hit.
Every displacement is then the quotient of two block sites' difference.
No bound for an arbitrary fundamental-domain representative is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {V : Type}

abbrev LatticeClass (p : 𝓞 K) := 𝓞 K ⧸ Ideal.span {p}

def latticeClass (p : 𝓞 K) : 𝓞 K →+* LatticeClass p :=
  Ideal.Quotient.mk (Ideal.span {p})

def rowOrigin (z : V → 𝓞 K) (p : 𝓞 K) (r : LatticeClass p) :=
  if h : ∃ v, latticeClass p (z v) = r then z h.choose else 0

def rowDisplacement (z : V → 𝓞 K) (p : 𝓞 K) (r : LatticeClass p) (v : V) :=
  quotient p (z v - rowOrigin z p r)

omit [NumberField K] in
theorem latticeClass_iff (p y u : 𝓞 K) :
    latticeClass p u = latticeClass p (-y) ↔ p ∣ y + u := by
  rw [latticeClass,Ideal.Quotient.eq,Ideal.mem_span_singleton,sub_neg_eq_add,add_comm]

omit [NumberField K] in
theorem rowOrigin_exists (z : V → 𝓞 K) (p : 𝓞 K) (r : LatticeClass p)
    {v : V} (h : latticeClass p (z v) = r) :
    ∃ w, rowOrigin z p r = z w ∧ latticeClass p (z w) = r := by
  have hs : ∃ w, latticeClass p (z w) = r := ⟨v,h⟩
  exact ⟨hs.choose,by rw [rowOrigin,dite_eq_left hs],hs.choose_spec⟩

omit [NumberField K] in
theorem rowDisplacement_bound (z : V → 𝓞 K) (p : 𝓞 K) (r : LatticeClass p)
    (S : Finset (𝓞 K))
    (hb : ∀ v w, p ∣ z v - z w → quotient p (z v - z w) ∈ S)
    {v : V} (h : latticeClass p (z v) = r) :
    rowDisplacement z p r v ∈ S := by
  obtain ⟨w,he,hw⟩ := rowOrigin_exists z p r h
  rw [rowDisplacement,he]
  exact hb v w (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (h.trans hw.symm)))

omit [NumberField K] in
theorem row_quotient (z : V → 𝓞 K) {p : 𝓞 K} (hp : p ≠ 0) (y : 𝓞 K)
    {v : V} (h : p ∣ y + z v) :
    quotient p (y + z v) =
      quotient p (y + rowOrigin z p (latticeClass p (-y))) +
        rowDisplacement z p (latticeClass p (-y)) v := by
  let r := latticeClass p (-y)
  have hv := (latticeClass_iff p y (z v)).mpr h
  obtain ⟨w,he,hw⟩ := rowOrigin_exists z p r hv
  rw [rowDisplacement,he]
  have h₁ := (latticeClass_iff p y (z w)).mp hw
  have h₂ : p ∣ z v - z w := Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq.mp (hv.trans hw.symm))
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  have hc : y + z v = p * (a + b) := by
    rw [mul_add,← ha,← hb]
    abel
  rw [hc,ha,hb,quotient_mul hp,quotient_mul hp,quotient_mul hp]

end SarnakK.PrimeTransfer
