module

public import SarnakK.KaiKSmallPlace

/-!
# Small ideal norms occupy a vanishing fraction of a coordinate box
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Slab
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {N m : ℕ}
local notation "dK" => Module.finrank ℚ K

def factor (e : Coordinates K) := Fintype.card (InfinitePlace K) * (width e)^dK

theorem enlarged_card (e : Coordinates K) (N : ℕ) :
    (centredBox e (↑(width e * N):ℝ)).card ≤ (width e)^dK * (centredBox e N).card := by
  rw [centredBox_card,centredBox_card,Nat.floor_natCast,Nat.floor_natCast,← mul_pow]
  apply Nat.pow_le_pow_left
  have hw : 1 ≤ width e := by unfold width; omega
  nlinarith

theorem cover_bound (e : Coordinates K) (hN : m*m ≤ 4*N) (hm : 0 < m)
    (U : ℕ) (hU : U ≤ m^dK) :
    ((centredBox e N).filter fun x => (Ideal.span {x}).absNorm ≤ U).card * m ≤
      factor e * (centredBox e N).card := by
  let S := Finset.univ.biUnion (slice e N m)
  have hsub : ((centredBox e N).filter fun x => (Ideal.span {x}).absNorm ≤ U) ⊆ S := by
    intro x hx
    obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
    obtain ⟨w,hw⟩ := small_place hm x (h.trans hU)
    exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,hw⟩⟩
  refine (Nat.mul_le_mul_right m ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun w _ => (slice_bound e hN hm w).trans
    (enlarged_card e N)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,factor,mul_assoc]

def root (N : ℕ) := ⌈(N:ℝ)^(1/3:ℝ)⌉₊

theorem root_bound (hN : 0 < N) : 0 < root N ∧ root N * root N ≤ 4*N := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hx : 1 ≤ (N:ℝ)^(1/3:ℝ) := Real.one_le_rpow h₁ (by norm_num)
  have hu : (root N:ℝ) ≤ 2 * (N:ℝ)^(1/3:ℝ) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)^(1/3:ℝ))
    unfold root
    linarith only [h,hx]
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_⟩
  have hc := mul_self_le_mul_self (Nat.cast_nonneg _) hu
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity : 0 < (N:ℝ))] at hc
  have h := Real.rpow_le_self_of_one_le h₁ (by norm_num : (1/3:ℝ)+1/3 ≤ 1)
  exact_mod_cast hc.trans (by nlinarith only [h] :
    (2:ℝ)*2 * (N:ℝ)^((1/3:ℝ)+1/3) ≤ 4*N)

theorem root_pow (d N : ℕ) :
    ⌈(N:ℝ)^((d:ℝ)/3)⌉₊ ≤ root N ^ d := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow,show (d:ℝ)/3 = 1/3*(d:ℝ) by ring,
    Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _

theorem small_count (e : Coordinates K) (hN : 0 < N) :
    ((centredBox e N).filter fun x =>
      (Ideal.span {x}).absNorm ≤ ⌈(N:ℝ)^((dK:ℝ)/3)⌉₊).card * root N ≤
      factor e * (centredBox e N).card :=
  cover_bound e (root_bound hN).2 (root_bound hN).1 _ (root_pow dK N)

end SarnakK.PrimeClasses.Kai.Slab
