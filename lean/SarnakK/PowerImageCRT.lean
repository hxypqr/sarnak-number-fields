module

public import Mathlib

/-!
# Chinese remaindering the image of the power map

The power need not be injective. A multiplicative equivalence
onto a product identifies the image with the product of the
images, including the case of the trivial group of units.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PowerImage
open scoped BigOperators

def size (d b : ℕ) : ℕ := Nat.card (↥(Set.range fun a : (ZMod b)ˣ => a ^ d))

def rangeProd {G H J : Type} [Monoid G] [Monoid H] [Monoid J]
    (d : ℕ) (e : G ≃* H × J) :
    (↥(Set.range fun a : G => a ^ d)) ≃
      (↥(Set.range fun a : H => a ^ d)) × (↥(Set.range fun a : J => a ^ d)) where
  toFun x := (⟨(e x.val).1, by
      obtain ⟨a,ha⟩ := x.property
      exact ⟨(e a).1, congrArg Prod.fst ((map_pow e a d).symm.trans (congrArg e ha))⟩⟩,
    ⟨(e x.val).2, by
      obtain ⟨a,ha⟩ := x.property
      exact ⟨(e a).2, congrArg Prod.snd ((map_pow e a d).symm.trans (congrArg e ha))⟩⟩)
  invFun y := ⟨e.symm (y.1.val,y.2.val), by
    obtain ⟨a,ha⟩ := y.1.property
    obtain ⟨b,hb⟩ := y.2.property
    exact ⟨e.symm (a,b), (map_pow e.symm (a,b) d).symm.trans
      (congrArg e.symm (Prod.ext ha hb))⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Prod.ext
    (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (y.1.val,y.2.val))))
    (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (y.1.val,y.2.val))))

theorem size_mul (d : ℕ) {m n : ℕ} (h : m.Coprime n) :
    size d (m * n) = size d m * size d n := by
  let e : (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans
      (@MulEquiv.prodUnits (ZMod m) (ZMod n) _ _)
  exact (Nat.card_congr (rangeProd d e)).trans (Nat.card_prod _ _)

theorem size_one (d : ℕ) : size d 1 = 1 := by
  letI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  unfold size
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨(1 : (ZMod 1)ˣ) ^ d,1,rfl⟩,?_⟩
  intro y
  exact Subtype.ext (Units.ext (Subsingleton.elim _ _))

theorem size_primeFactors (d : ℕ) {b : ℕ} (hb : 0 < b) :
    size d b = ∏ p ∈ b.primeFactors, size d (p ^ b.factorization p) :=
  Nat.multiplicative_factorization (size d) (fun _ _ h => size_mul d h) (size_one d) hb.ne'

end SarnakK.PowerImage
