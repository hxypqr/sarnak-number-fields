module

public import SarnakK.OrbitOrders

/-!
# Scalar units in the orbit of a maximal-order vector

Equality of stabilizer classes gives equality after acting on the
vector. Its exact additive order then detects the scalar power modulo
the denominator. No injectivity of the map from scalar units to the
acting group is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrbitOrders
open scoped Classical

variable {G A : Type} {b : ℕ}

theorem smul_eq_of_class_eq [CommGroup A] [MulAction A G] {z : G} {s t : A}
    (h : QuotientGroup.mk' (MulAction.stabilizer A z) s =
      QuotientGroup.mk' (MulAction.stabilizer A z) t) : s • z = t • z := by
  have he : s⁻¹ * t ∈ MulAction.stabilizer A z := QuotientGroup.eq.mp h
  change (s⁻¹ * t) • z = z at he
  rw [mul_smul] at he
  exact (congrArg (fun w : G => s • w) he.symm).trans (smul_inv_smul s (t • z))

theorem scalar_eq_mod_order [AddCommGroup G] {z : G} (hz : addOrderOf z = b)
    {m n : ℕ} (h : m • z = n • z) : (m : ZMod b) = (n : ZMod b) := by
  have hle (i j : ℕ) (hij : i ≤ j) (he : i • z = j • z) : (i : ZMod b) = (j : ZMod b) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
    have hk : k • z = 0 := add_left_cancel
      (show i • z + k • z = i • z + 0 by rw [← add_smul, add_zero, he])
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hz] at hk
    obtain ⟨t,rfl⟩ := hk
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  rcases le_total m n with hmn | hnm
  · exact hle _ _ hmn h
  · exact (hle _ _ hnm h.symm).symm

/-- An arbitrary choice of a scalar representative for each power
class gives an injection into the orbit quotient. -/
theorem scalar_orbit_lower [AddCommGroup G] [CommGroup A] [Finite A] [MulAction A G]
    (z : G) (hb : 0 < b) (hz : addOrderOf z = b) (d : ℕ)
    (f : (ZMod b)ˣ → A) (hf : ∀ a, f a • z = (a.val.val ^ d) • z) :
    Nat.card (↥(Set.range fun a : (ZMod b)ˣ => a ^ d)) ≤
      Nat.card (A ⧸ MulAction.stabilizer A z) := by
  letI : NeZero b := ⟨hb.ne'⟩
  let P := Set.range fun a : (ZMod b)ˣ => a ^ d
  have hp (t : ↥P) : ∃ a : (ZMod b)ˣ, a ^ d = t.val := t.property
  choose r hr using hp
  refine Nat.card_le_card_of_injective
    (fun t : ↥P => QuotientGroup.mk' (MulAction.stabilizer A z) (f (r t))) ?_
  intro s t he
  have hst : f (r s) • z = f (r t) • z := smul_eq_of_class_eq he
  rw [hf, hf] at hst
  have heq := scalar_eq_mod_order hz hst
  rw [Nat.cast_pow, Nat.cast_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at heq
  apply Subtype.ext
  rw [← hr s, ← hr t]
  exact Units.ext heq

/-- The fibres of the power map on a commutative group are translates
of the subgroup of d-th roots. The formula also covers d = 0. -/
theorem power_image_mul_roots (U : Type) [CommGroup U] (d : ℕ) :
    Nat.card (↥(Set.range fun a : U => a ^ d)) * Nat.card {a : U // a ^ d = 1} =
      Nat.card U := by
  let P := Set.range fun a : U => a ^ d
  let R := {a : U // a ^ d = 1}
  have hp (t : ↥P) : ∃ a : U, a ^ d = t.val := t.property
  choose r hr using hp
  let F : ↥P × R → U := fun s => r s.1 * s.2.val
  have hF (s : ↥P) (k : R) : (r s * k.val) ^ d = s.val := by
    rw [mul_pow, hr, k.property, mul_one]
  rw [← Nat.card_prod]
  refine Nat.card_eq_of_bijective F ⟨?_,?_⟩
  · rintro ⟨s,i⟩ ⟨t,j⟩ he
    change r s * i.val = r t * j.val at he
    have hst : s = t := Subtype.ext ((hF s i).symm.trans
      ((congrArg (fun a : U => a ^ d) he).trans (hF t j)))
    subst t
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
  · intro a
    let s : ↥P := ⟨a ^ d,a,rfl⟩
    have hk : ((r s)⁻¹ * a) ^ d = 1 := by
      rw [mul_pow, inv_pow, hr, show s.val = a ^ d from rfl, inv_mul_cancel]
    refine ⟨(s,⟨(r s)⁻¹ * a,hk⟩),?_⟩
    change r s * ((r s)⁻¹ * a) = a
    rw [← mul_assoc, mul_inv_cancel, one_mul]

theorem unit_power_image_mul_roots (hb : 0 < b) (d : ℕ) :
    Nat.card (↥(Set.range fun a : (ZMod b)ˣ => a ^ d)) *
      Nat.card {a : (ZMod b)ˣ // a ^ d = 1} = Nat.totient b := by
  letI : NeZero b := ⟨hb.ne'⟩
  rw [power_image_mul_roots, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

theorem totient_le_orbit_mul_roots [AddCommGroup G] [CommGroup A] [Finite A] [MulAction A G]
    (z : G) (hb : 0 < b) (hz : addOrderOf z = b) (d : ℕ)
    (f : (ZMod b)ˣ → A) (hf : ∀ a, f a • z = (a.val.val ^ d) • z) :
    Nat.totient b ≤ Nat.card (A ⧸ MulAction.stabilizer A z) *
      Nat.card {a : (ZMod b)ˣ // a ^ d = 1} := by
  rw [← unit_power_image_mul_roots hb d]
  exact Nat.mul_le_mul_right _ (scalar_orbit_lower z hb hz d f hf)

end SarnakK.OrbitOrders
