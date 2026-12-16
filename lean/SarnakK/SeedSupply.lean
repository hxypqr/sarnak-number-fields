module

public import SarnakK.SeedBand
public import SarnakK.SeedPeriod

/-!
# Constructing the labelled prime supply

The small pool uses dyadic exponents in [m,m²). The reservoir uses
[m⁵,2m⁵]. Both pools eventually avoid every prime of the fixed
denominator. The balancing choices can be made after the supply.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Finset Filter NumberField Hecke PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K}
    {m : ℕ} {a : 𝓞 K} {c : ℝ} {S : Finset (𝓞 K)}

theorem avoids_dyadic (A : BallSupply K) (ha : a ≠ 0)
    {i : ℕ} (hi : 2 * Ideal.absNorm (Ideal.span {a}) ≤ i)
    {x : 𝓞 K} (hx : x ∈ A.T (2^i)) : a ∉ Ideal.span {x} := by
  intro h
  have hle : Ideal.absNorm (Ideal.span {x}) ≤ Ideal.absNorm (Ideal.span {a}) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero
      (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp ha)))
      (Ideal.absNorm_dvd_absNorm_of_le
        (Ideal.span_singleton_le_span_singleton.mpr (Ideal.mem_span_singleton.mp h)))
  have hlt : 2 * (Ideal.absNorm (Ideal.span {a}) : ℝ) < ((base K ^ i : ℕ) : ℝ) := by
    exact_mod_cast hi.trans_lt (Nat.lt_pow_self (base_gt K))
  have hle' := (band_norm A hx).1.trans (Nat.cast_le.mpr hle)
  linarith only [hlt,hle',Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span {a}))]

theorem last_band (hm : 2 ≤ m) (ha : a ≠ 0) (hsize : 2 * Ideal.absNorm (Ideal.span {a}) ≤ m)
    (hS : S ⊆ dyadicSet A (Ico m (m*m))) {F : Finset (𝓞 K)}
    (hf : F ∈ S.powersetCard m) :
    finalIndex (base K) (m^5) (partialNorm a F) ∈ Icc (m^5) (2*m^5) ∧
    base K ^ (2*m^5) ≤ partialNorm a F * base K ^ finalIndex (base K) (m^5) (partialNorm a F) ∧
    partialNorm a F * base K ^ finalIndex (base K) (m^5) (partialNorm a F) ≤
      base K ^ (2*m^5+1) := by
  have hb : Ideal.absNorm (Ideal.span {a}) ≤ base K ^ m :=
    (show Ideal.absNorm (Ideal.span {a}) ≤ m by omega).trans (Nat.lt_pow_self (base_gt K)).le
  obtain ⟨hl,hu⟩ := partialNorm_bounds A hm ha hb hS hf
  exact finalIndex_spec (base_gt K) hl hu

def Reservoir.products (Z : Reservoir A (m^5) c)
    (hm : 2 ≤ m) (ha : a ≠ 0) (hsize : 2 * Ideal.absNorm (Ideal.span {a}) ≤ m)
    (hS : S ⊆ dyadicSet A (Ico m (m*m))) : ProductData K := by
  have hmul : m*m ≤ m^5 := by
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hle : m ≤ m^5 := le_trans (by nlinarith : m ≤ m*m) hmul
  let I := Ico m (m*m) ∪ Icc (m^5) (2*m^5)
  have hsub : S ∪ Z.L ⊆ dyadicSet A I := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (hS h)
      exact mem_biUnion.mpr ⟨i,mem_union_left _ hi,hx⟩
    · obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (Z.subset h)
      exact mem_biUnion.mpr ⟨i,mem_union_right _ hi,hx⟩
  refine { a := a, nz := ha, S := S, L := Z.L,
           R := fun F => Z.R (finalIndex (base K) (m^5) (partialNorm a F)), m := m,
           cover := fun _ h => Z.inside _ (last_band hm ha hsize hS h).1,
           disjoint := ?_,
           prime := fun i hi => dyadic_prime A.T A.bounds I i (hsub hi),
           inj := (dyadic_injOn A.T A.inj A.bounds I).mono hsub,
           avoids := ?_ }
  · refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (hS hx)
    obtain ⟨j,hj,hy⟩ := mem_biUnion.mp (Z.subset hy)
    exact (ne_of_lt (((mem_Ico.mp hi).2.trans_le hmul).trans_le (mem_Icc.mp hj).1))
      (dyadic_ideal_unique A.T A.inj A.bounds i j x hx x hy rfl).1
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (hsub hx)
    apply avoids_dyadic A ha _ hx
    exact hsize.trans ((mem_union.mp hi).elim (fun h => (mem_Ico.mp h).1)
      (fun h => hle.trans (mem_Icc.mp h).1))

end SarnakK.Seed
