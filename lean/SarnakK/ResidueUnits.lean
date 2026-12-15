module

public import SarnakK.ColourMatrix

/-!
# Units in the residue ring at a maximal denominator

The rational prime below a label is divisible by that label in the
ring of integers. Its Bézout inverse modulo the denominator therefore
supplies an inverse for the label as well. The modulus can be composite.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ColourMatrix
open scoped NumberField

theorem nat_residue_unit (K : Type) [Field K] {n b : ℕ} (hc : n.Coprime b) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(b : 𝓞 K)}) (n : 𝓞 K)) := by
  let I := Ideal.span ({(b : 𝓞 K)} : Set (𝓞 K))
  have hz : (b : 𝓞 K ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hbez := Nat.gcd_eq_gcd_ab n b
  rw [hc.gcd_eq_one] at hbez
  have he := congrArg (fun z : ℤ => (z : 𝓞 K ⧸ I)) hbez
  push_cast at he
  rw [hz, zero_mul, add_zero] at he
  rw [map_natCast]
  exact isUnit_iff_exists_inv.mpr ⟨_,he.symm⟩

theorem prime_residue_unit {K : Type} [Field K] [NumberField K] {p : 𝓞 K} {b : ℕ}
    (hp : Prime (Ideal.span {p})) (hc : (rationalBelow p).Coprime b) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(b : 𝓞 K)}) p) := by
  have hd : p ∣ (rationalBelow p : 𝓞 K) := Ideal.mem_span_singleton.mp (rationalBelow_spec hp).2
  exact isUnit_of_dvd_unit (map_dvd (Ideal.Quotient.mk (Ideal.span {(b : 𝓞 K)})) hd)
    (nat_residue_unit K hc)

theorem scalar_residue_unit (K : Type) [Field K] [NumberField K] {b : ℕ} (a : (ZMod b)ˣ) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(b : 𝓞 K)}) (a.val.val : 𝓞 K)) :=
  nat_residue_unit K (ZMod.val_coe_unit_coprime a)

theorem residue_units_finite (K : Type) [Field K] [NumberField K] {b : ℕ} (hb : 0 < b) :
    Finite (𝓞 K ⧸ Ideal.span {(b : 𝓞 K)})ˣ := by
  let I := Ideal.span ({(b : 𝓞 K)} : Set (𝓞 K))
  have : Finite (𝓞 K ⧸ I) := by
    apply (Ideal.absNorm_ne_zero_iff I).mp
    unfold I
    rw [Ideal.absNorm_span_natCast]
    exact pow_ne_zero _ hb.ne'
  exact Finite.of_injective (fun a : (𝓞 K ⧸ I)ˣ => a.val) (fun _ _ h => Units.ext h)

end SarnakK.ColourMatrix
