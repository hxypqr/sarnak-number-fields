module

public import SarnakK.SeedSupply

/-!
# Common scale of the product divisors

The upper endpoint also bounds the norms of every prime used in the
resolving period. The estimate is unchanged under arbitrary integral
unit corrections on the products.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Finset NumberField Hecke
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def normScale (K : Type) [Field K] [NumberField K] (m : ℕ) := base K ^ (2*m^5)

def normCap (K : Type) [Field K] [NumberField K] (m : ℕ) := base K ^ (2*m^5+2)

theorem ProductData.norm_raw (D : ProductData K) (u : ProductIndex K) :
    Ideal.absNorm (Ideal.span {D.raw u}) =
      partialNorm D.a u.1 * Ideal.absNorm (Ideal.span {u.2}) := by
  rw [ProductData.raw,← Ideal.span_singleton_mul_span_singleton,
    ← Ideal.span_singleton_mul_span_singleton,← Ideal.prod_span_singleton,
    map_mul,map_mul,map_prod,partialNorm,mul_assoc]

theorem ProductData.norm_value (D : ProductData K) (η : ProductIndex K → (𝓞 K)ˣ)
    (u : ProductIndex K) :
    Ideal.absNorm (Ideal.span {D.value η u}) = Ideal.absNorm (Ideal.span {D.raw u}) := by
  rw [ProductData.value,Ideal.span_singleton_mul_left_unit (η u).isUnit]

variable {A : BallSupply K} {m : ℕ} {a : 𝓞 K} {c : ℝ} {S : Finset (𝓞 K)}
    (Z : Reservoir A (m^5) c) (hm : 2 ≤ m) (ha : a ≠ 0)
    (hsize : 2 * Ideal.absNorm (Ideal.span {a}) ≤ m)
    (hS : S ⊆ dyadicSet A (Ico m (m*m)))

theorem Reservoir.norm_range (u : ProductIndex K)
    (hu : u ∈ (Z.products hm ha hsize hS).pairs) :
    (3:ℝ)/4 * normScale K m ≤
      Ideal.absNorm (Ideal.span {(Z.products hm ha hsize hS).raw u}) ∧
    Ideal.absNorm (Ideal.span {(Z.products hm ha hsize hS).raw u}) ≤ normCap K m := by
  let i := finalIndex (base K) (m^5) (partialNorm a u.1)
  have h : u.1 ∈ S.powersetCard m ∧ u.2 ∈ Z.R i := mem_sigma.mp hu
  obtain ⟨hi,hlo,hhi⟩ := last_band hm ha hsize hS h.1
  have hx : u.2 ∈ A.T (2^i) := Z.band _ hi h.2
  rw [ProductData.norm_raw]
  constructor
  · rw [Nat.cast_mul]
    have hl : (normScale K m : ℝ) ≤ (partialNorm a u.1 : ℝ) * ((base K ^ i : ℕ) : ℝ) :=
      (Nat.cast_le.mpr hlo).trans_eq (Nat.cast_mul _ _)
    exact (mul_le_mul_of_nonneg_left hl (by norm_num : 0 ≤ (3:ℝ)/4)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (band_norm A hx).1 (Nat.cast_nonneg _))
  · refine (Nat.mul_le_mul_left _ (band_upper A hx)).trans ?_
    change partialNorm a u.1 * base K ^ (i+1) ≤ base K ^ (2*m^5+2)
    rw [pow_succ (base K) i,← mul_assoc,pow_succ (base K) (2*m^5+1)]
    exact Nat.mul_le_mul_right _ hhi

theorem Reservoir.prime_cap (i : 𝓞 K)
    (hi : i ∈ (Z.products hm ha hsize hS).S ∪ (Z.products hm ha hsize hS).L) :
    Ideal.absNorm (Ideal.span {i}) ≤ normCap K m := by
  rcases mem_union.mp hi with h|h
  · obtain ⟨j,hj,hi⟩ := mem_biUnion.mp (hS h)
    have ht : m*m ≤ m^5 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
    exact (band_upper A hi).trans (Nat.pow_le_pow_right (base_gt K).le
      (by have := (mem_Ico.mp hj).2; omega : j+1 ≤ 2*m^5+2))
  · obtain ⟨j,hj,hi⟩ := mem_biUnion.mp (Z.subset h)
    exact (band_upper A hi).trans (Nat.pow_le_pow_right (base_gt K).le
      (by have := (mem_Icc.mp hj).2; omega : j+1 ≤ 2*m^5+2))

end SarnakK.Seed
