module

public import SarnakK.RowSignKernel
public import SarnakK.RowSignDensity
public import SarnakK.BoxResidue

/-!
# Residue density inside a common modulus of comparable size
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

open NumberField PrimeTransfer

variable {K : Type} [Field K] [NumberField K] {p : 𝓞 K} {q N : ℕ}
local notation "dK" => Module.finrank ℚ K

omit [NumberField K] in
theorem sliceSupport_card (B : Finset (𝓞 K)) (p : 𝓞 K) (r : LatticeClass p) :
    (sliceSupport B p r).card = (B.filter (fun x => latticeClass p x = r)).card := by
  unfold sliceSupport
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  exact (slicePoint_quotient B p r (Finset.mem_filter.mp hx).2).symm.trans
    ((congrArg (slicePoint B p r) he).trans
      (slicePoint_quotient B p r (Finset.mem_filter.mp hy).2))

theorem sliceSupport_lower (e : Coordinates K) (N : ℕ) (hp : p ≠ 0)
    (r : LatticeClass p) :
    (N - Ideal.absNorm (Ideal.span {p}))^dK ≤
      Ideal.absNorm (Ideal.span {p}) * (sliceSupport (cube e N) p r).card := by
  let z := -Quotient.out r
  have hz : latticeClass p z = -r := by
    unfold z
    rw [map_neg]
    exact congrArg Neg.neg (Ideal.Quotient.mk_out r)
  have hI : Ideal.span {p} ≠ (⊥ : Ideal (𝓞 K)) := mt Ideal.span_singleton_eq_bot.mp hp
  have h := (box_residue_count e (Ideal.span {p}) hI z N).1
  rw [sliceSupport_card]
  have he (x : 𝓞 K) : z+x ∈ Ideal.span {p} ↔ latticeClass p x = r := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change latticeClass p (z+x) = 0 ↔ _
    rw [map_add,hz,neg_add_eq_zero]
    exact eq_comm
  simpa only [Finset.filter_image,he,Finset.card_image_of_injective _
    (add_right_injective z)] using h

theorem sliceSupport_dense [Fintype (ModRing K q)] [Fintype (LatticeClass p)]
    (e : Coordinates K) (hp : p ≠ 0) (hq : Ideal.absNorm (Ideal.span {p}) ∣ q)
    (hN : 2 * Ideal.absNorm (Ideal.span {p}) ≤ N) (hu : q ≤ 3*N) (r : LatticeClass p) :
    (Fintype.card ↥(sliceProjection hq).ker : ℝ) ≤
      (6:ℝ)^dK * (sliceSupport (cube e N) p r).card := by
  let m := Ideal.absNorm (Ideal.span {p})
  have hm : 0 < m := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
    (mt Ideal.span_singleton_eq_bot.mp hp))
  have h₀ : q ≤ 6 * (N-m) := by unfold m; omega
  have hc : Fintype.card ↥(sliceProjection hq).ker ≤
      6^dK * (sliceSupport (cube e N) p r).card := by
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      _ = q^dK := sliceProjection_card hq
      _ ≤ (6 * (N-m)) ^ dK := Nat.pow_le_pow_left h₀ _
      _ = 6^dK * (N-m)^dK := mul_pow _ _ _
      _ ≤ 6^dK * (m * (sliceSupport (cube e N) p r).card) :=
        Nat.mul_le_mul_left _ (sliceSupport_lower e N hp r)
      _ = _ := mul_left_comm _ _ _
  exact_mod_cast hc

end SarnakK
