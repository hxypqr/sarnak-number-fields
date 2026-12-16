module

public import SarnakK.IdealLaw

/-!
# Exposing a fixed alignment together with any finite list of residues

The list may include repeated moduli. Only independence from the
unexposed band requires coprimality.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open scoped Classical

variable {R I : Type} [CommRing R] (q : Ideal R) (p : I → Ideal R)

def exposedLevel : Ideal R := q ⊓ ⨅ i, p i

theorem exposedLevel_left : exposedLevel q p ≤ q := inf_le_left

theorem exposedLevel_right (i : I) : exposedLevel q p ≤ p i :=
  inf_le_right.trans (iInf_le p i)

theorem exposedLevel_coprime [Fintype I] {r : Ideal R} (h : IsCoprime q r)
    (hp : ∀ i, IsCoprime (p i) r) : IsCoprime (exposedLevel q p) r := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  refine top_unique (le_trans ?_ (sup_le_sup_right Ideal.mul_le_inf _))
  rw [Ideal.mul_sup_eq_of_coprime_left h.sup_eq]
  exact (IdealLaw.coprime_all r p fun i => (hp i).symm).symm.sup_eq.ge

theorem exposedLevel_finite [Finite I] [Finite (R ⧸ q)] [∀ i, Finite (R ⧸ p i)] :
    Finite (R ⧸ exposedLevel q p) := by
  let f (z : R ⧸ exposedLevel q p) : (R ⧸ q) × (∀ i, R ⧸ p i) :=
    (Ideal.Quotient.factor (exposedLevel_left q p) z,
      fun i => Ideal.Quotient.factor (exposedLevel_right q p i) z)
  refine Finite.of_injective f ?_
  intro x y h
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq.mpr
  refine ⟨Ideal.Quotient.eq.mp (congrArg Prod.fst h),?_⟩
  exact Ideal.mem_iInf.mpr fun i => Ideal.Quotient.eq.mp (congrFun (congrArg Prod.snd h) i)

end SarnakK.OrdinaryLaw
