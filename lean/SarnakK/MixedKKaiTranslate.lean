module

public import SarnakK.MixedKKaiOneStrip

/-!
# Packing integer translates in a thin archimedean slab
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)

variable {N k : ℕ}

def basisSize (e : Coordinates K) :=
  ∑ i : Fin dK, ((e 1 i).natAbs:ℝ)

theorem basisSize_nonneg (e : Coordinates K) : 0 ≤ basisSize e := by
  unfold basisSize
  positivity

theorem translate_box {e : Coordinates K} {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    {x : 𝓞 K} (hx : x ∈ centredBox e (C*R)) {n : ℕ} (hn : (n:ℝ) ≤ R) :
    x + (n:𝓞 K) ∈ centredBox e ((C+basisSize e)*R) := by
  rw [mem_centredBox]
  intro i
  have h₀ := (Nat.le_floor_iff (mul_nonneg hC hR)).mp ((mem_centredBox _ _ _).mp hx i)
  have hh : ((e 1 i).natAbs:ℝ) ≤ basisSize e :=
    Finset.single_le_sum (f:=fun j => ((e 1 j).natAbs:ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ _)
  rw [show (n:𝓞 K) = n • (1:𝓞 K) by simp,map_add,Pi.add_apply,map_nsmul,
    Pi.smul_apply,nsmul_eq_mul]
  apply Nat.le_floor
  refine (Nat.cast_le.mpr (Int.natAbs_add_le ..)).trans ?_
  rw [Nat.cast_add,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,add_mul]
  exact add_le_add h₀ ((mul_le_mul hn hh (Nat.cast_nonneg _) hR).trans_eq (mul_comm ..))

theorem translate_separation {x y : 𝓞 K} {Z : ℝ} (φ : K →+* ℂ)
    (hx : ‖φ (x:K)‖ ≤ Z) (hy : ‖φ (y:K)‖ ≤ Z)
    {r i j : ℕ} (hr : 2*Z < (r:ℝ))
    (he : x + ((i*r:ℕ):𝓞 K) = y + ((j*r:ℕ):𝓞 K)) : i = j := by
  have h := congrArg (fun u : 𝓞 K => φ (u:K)) he
  simp only [map_add,map_natCast] at h
  have he' : (↑(i*r:ℕ):ℂ) - ↑(j*r:ℕ) = φ (y:K) - φ (x:K) :=
    sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (φ (x:K))]; exact h)
  have h₁ : ‖(↑(i*r:ℕ):ℂ) - ↑(j*r:ℕ)‖ ≤ 2*Z := by
    rw [he',two_mul]
    exact (norm_sub_le ..).trans (add_le_add hy hx)
  have h₂ := (abs_norm_sub_norm_le (↑(i*r:ℕ):ℂ) (↑(j*r:ℕ):ℂ)).trans h₁
  rw [Complex.norm_natCast,Complex.norm_natCast,Nat.cast_mul,Nat.cast_mul,← sub_mul,abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ r from Nat.cast_nonneg _)] at h₂
  by_contra hn
  have ha : (1:ℝ) ≤ |(i:ℝ)-j| := by
    rcases lt_or_gt_of_ne hn with hh|hh
    · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hh))]
      have hh' : (i:ℝ)+1 ≤ j := by exact_mod_cast hh
      linarith
    rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hh))]
    have hh' : (j:ℝ)+1 ≤ i := by exact_mod_cast hh
    linarith
  exact hr.not_ge ((le_mul_of_one_le_left (Nat.cast_nonneg _) ha).trans h₂)

def slabCost (e : Coordinates K) (C : ℝ) := (2*(C+basisSize e)+1)^dK

theorem slabCost_pos (e : Coordinates K) {C : ℝ} (hC : 0 ≤ C) : 0 < slabCost e C := by
  have := basisSize_nonneg e
  unfold slabCost
  positivity

theorem slab_packing {e : Coordinates K} {R C Z : ℝ} (hR : 1 ≤ R)
    (hC : 0 ≤ C) (hZ : 0 ≤ Z) {S : Finset (𝓞 K)} (hs : S ⊆ centredBox e (C*R))
    (φ : K →+* ℂ) (hu : ∀ x ∈ S, ‖φ (x:K)‖ ≤ Z) :
    (S.card:ℝ) * R ≤ slabCost e C * R^dK * (2*Z+1) := by
  let r := ⌊2*Z⌋₊ + 1
  let M := ⌈R / r⌉₊
  have hr : 2*Z < (r:ℝ) := by
    simpa only [r,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (2*Z)
  have hr' : 0 < (r:ℝ) := by unfold r; positivity
  have hR' := zero_lt_one.trans_le hR
  have htr (i : ℕ) (hi : i ∈ Finset.range M) : ((i*r:ℕ):ℝ) ≤ R := by
    rw [Nat.cast_mul,← le_div_iff₀ hr']
    exact (Nat.lt_ceil.mp (Finset.mem_range.mp hi)).le
  have hh : (S ×ˢ Finset.range M).card ≤ (centredBox e ((C+basisSize e)*R)).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1 + ((p.2*r:ℕ):𝓞 K)) ?_ ?_
    · intro p hp
      obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp
      exact translate_box hR'.le hC (hs hp₁) (htr _ hp₂)
    intro p hp q hq he
    have h₁ := translate_separation φ (hu _ (Finset.mem_product.mp hp).1)
      (hu _ (Finset.mem_product.mp hq).1) hr he
    dsimp only at he
    rw [h₁] at he
    exact Prod.ext (add_right_cancel he) h₁
  rw [Finset.card_product,Finset.card_range,OrdinaryLaw.centredBox_card] at hh
  have hh' := (Nat.cast_le (α:=ℝ)).mpr hh
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at hh'
  have hc' : 2*↑⌊(C+basisSize e)*R⌋₊ + (1:ℝ) ≤ (2*(C+basisSize e)+1)*R := by
    have := basisSize_nonneg e
    nlinarith [Nat.floor_le (mul_nonneg (add_nonneg hC this) hR'.le)]
  have hh'' := hh'.trans (pow_le_pow_left₀ (by positivity) hc' dK)
  rw [mul_pow] at hh''
  have hm : R ≤ (M:ℝ) * r := (div_le_iff₀ hr').mp (Nat.le_ceil _)
  have hu' : (r:ℝ) ≤ 2*Z+1 := by
    rw [show (r:ℝ) = ↑⌊2*Z⌋₊ + (1:ℝ) by simp [r]]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hh'' hu' hr'.le
    (mul_nonneg (slabCost_pos e hC).le (by positivity))

end SarnakK.PrimeClasses.Kai.Vaughan
