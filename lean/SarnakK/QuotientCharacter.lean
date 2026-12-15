module

public import SarnakK.ResidueOrbit
public import SarnakK.QuotientTwist

/-!
# Inverse quotient characters on the residue ring

Pull back a character to the unit group and extend it by zero
on nonunits. Surjectivity of the quotient preserves nontriviality.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open SarnakK.ColourMatrix
open scoped NumberField

section Character
variable {R : Type} [CommRing R] (H : Subgroup Rˣ)
    (ψ : AddChar (Additive (Rˣ ⧸ H)) ℂ)

def quotientUnitHom : Rˣ →* ℂˣ where
  toFun x := (ψ.val_isUnit (Additive.ofMul ((QuotientGroup.mk' H x)⁻¹))).unit
  map_one' := by
    apply Units.ext
    change ψ (Additive.ofMul ((QuotientGroup.mk' H 1)⁻¹)) = 1
    rw [map_one, inv_one]
    exact ψ.map_zero_eq_one
  map_mul' x y := by
    apply Units.ext
    change ψ (Additive.ofMul ((QuotientGroup.mk' H (x * y))⁻¹)) =
      ψ (Additive.ofMul ((QuotientGroup.mk' H x)⁻¹)) *
        ψ (Additive.ofMul ((QuotientGroup.mk' H y)⁻¹))
    rw [map_mul]
    refine Eq.trans (congrArg (fun t : Rˣ ⧸ H => ψ (Additive.ofMul t))
      (mul_inv_rev (QuotientGroup.mk' H x) (QuotientGroup.mk' H y))) ?_
    rw [mul_comm (ψ (Additive.ofMul ((QuotientGroup.mk' H x)⁻¹)))]
    exact ψ.map_add_eq_mul (Additive.ofMul ((QuotientGroup.mk' H y)⁻¹))
      (Additive.ofMul ((QuotientGroup.mk' H x)⁻¹))

def quotientCharacter : MulChar R ℂ := MulChar.ofUnitHom (quotientUnitHom H ψ)

theorem quotientCharacter_unit (x : Rˣ) :
    quotientCharacter H ψ (x : R) = ψ (Additive.ofMul ((QuotientGroup.mk' H x)⁻¹)) :=
  MulChar.ofUnitHom_coe (quotientUnitHom H ψ) x

theorem quotientCharacter_nonunit {x : R} (hx : ¬ IsUnit x) : quotientCharacter H ψ x = 0 :=
  MulChar.map_nonunit _ hx

theorem quotientCharacter_eq_one_iff : quotientCharacter H ψ = 1 ↔ ψ = 0 := by
  rw [MulChar.eq_one_iff, AddChar.eq_zero_iff]
  constructor
  · intro h t
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective H ((Additive.toMul t)⁻¹)
    have he := h x
    rw [quotientCharacter_unit, hx] at he
    exact (congrArg (fun s : Rˣ ⧸ H => ψ (Additive.ofMul s))
      (inv_inv (Additive.toMul t))).symm.trans he
  · intro h x
    rw [quotientCharacter_unit]
    exact h _

end Character

theorem quotientCharacter_label {K : Type} [Field K] [NumberField K] {b : ℕ}
    (H : Subgroup (labelRing K b)ˣ) (ψ : AddChar (Additive ((labelRing K b)ˣ ⧸ H)) ℂ)
    (p : 𝓞 K) (hp : Prime (Ideal.span {p})) (hn : ¬ rationalBelow p ∣ b) :
    quotientCharacter H ψ (reduceLabel K b p) =
      ψ (Additive.ofMul ((QuotientGroup.mk' H (labelUnit b p))⁻¹)) := by
  rw [← labelUnit_spec p hp hn]
  exact quotientCharacter_unit H ψ (labelUnit b p)

end SarnakK.Frequency
