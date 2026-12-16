module

public import SarnakK.MixedKKaiFibers

/-!
# Pointwise Gram estimates with decay in both ideal norms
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

def gram (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) :=
  rowGram (window K (ceilingNorm K N)) weight (longPairs e N W)

def gramScale (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (I J : IdlK) :=
  ‖gram e N W I J‖ * (weight I * weight J) / (boxSize e N)^2

variable {e : Coordinates K} {W : 𝓞 K → ℂ} {I J : Ideal (𝓞 K)}

theorem gram_switch (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (I J : IdlK) :
    ‖gram e N W I J‖ = ‖gram e N W J I‖ := by
  have he : gram e N W I J = conj (gram e N W J I) := by
    simp only [gram,rowGram,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,RCLike.norm_conj]

theorem gramScale_switch (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (I J : IdlK) :
    gramScale e N W I J = gramScale e N W J I := by
  unfold gramScale
  rw [gram_switch,mul_comm (weight I)]

theorem gramScale_nonneg (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (I J : IdlK) :
    0 ≤ gramScale e N W I J := by
  unfold gramScale weight
  positivity

theorem gram_one_side (hL : 0 ≤ Real.log (N:ℝ))
    (hp : Packed e N) (hf : FewGenerators e N k)
    (hW : ∀ x ∈ centredBox e N, ‖W x‖ ≤ 1) (hi : I ≠ 0) (J : IdlK) :
    ‖gram e N W I J‖ * weight I ^ 2 ≤ Real.log (N:ℝ)^(k+2) * (boxSize e N)^2 := by
  let S := window K (ceilingNorm K N)
  let L := Real.log (N:ℝ)
  let B := boxSize e N
  have hb := boxSize_pos e N
  have hw := positive_weight hi
  have ht := (le_div_iff₀ hw).mp ((longPairs_sum hW hi S).trans (hp I hi))
  have hrow (D : IdlK) :
      ‖(weight D:ℂ) * longPairs e N W D I * conj (longPairs e N W D J)‖ * weight I ^ 2 ≤
        L * B * L^k * (‖longPairs e N W D I‖ * weight I) := by
    by_cases h : longPairs e N W D I = 0
    · simp [h]
    have hd : 0 ≤ weight D := Nat.cast_nonneg _
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd,RCLike.norm_conj]
    have h₁ := longPairs_cut hp h
    have h₂ := (longPairs_bound hW D J).trans (hf _)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂
      (norm_nonneg _) (mul_nonneg hL hb.le)) (mul_nonneg (norm_nonneg _) hw.le))
    ring
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) (sq_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun D _ => hrow D).trans ?_
  rw [← Finset.mul_sum,← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_left ht
    (mul_nonneg (mul_nonneg hL hb.le) (pow_nonneg hL k))).trans_eq
      (by rw [pow_add]; ring)

theorem gram_scale_one_side (hL : 0 ≤ Real.log (N:ℝ))
    (hp : Packed e N) (hf : FewGenerators e N k)
    (hW : ∀ x ∈ centredBox e N, ‖W x‖ ≤ 1) (hi : I ≠ 0) (J : IdlK) :
    gramScale e N W I J * weight I ≤ Real.log (N:ℝ)^(k+2) * weight J := by
  have h := mul_le_mul_of_nonneg_right (gram_one_side hL hp hf hW hi J)
    (show 0 ≤ weight J from Nat.cast_nonneg _)
  rw [gramScale,div_mul_eq_mul_div,div_le_iff₀ (pow_pos (boxSize_pos e N) _)]
  convert h using 1 <;> ring

theorem gram_scale_upper (hL : 0 ≤ Real.log (N:ℝ))
    (hp : Packed e N) (hf : FewGenerators e N k)
    (hW : ∀ x ∈ centredBox e N, ‖W x‖ ≤ 1) (hi : I ≠ 0) (hj : J ≠ 0) :
    gramScale e N W I J ≤ Real.log (N:ℝ)^(k+2) := by
  rcases le_total (weight J) (weight I) with h|h
  · exact le_of_mul_le_mul_right ((gram_scale_one_side hL hp hf hW hi J).trans
      (mul_le_mul_of_nonneg_left h (pow_nonneg hL _))) (positive_weight hi)
  rw [gramScale_switch]
  exact le_of_mul_le_mul_right ((gram_scale_one_side hL hp hf hW hj I).trans
    (mul_le_mul_of_nonneg_left h (pow_nonneg hL _))) (positive_weight hj)

theorem exists_factor (h : 0 < gramScale e N W I J) :
    splitAt K N < I.absNorm ∧ splitAt K N < J.absNorm ∧
    ∃ D ∈ window K (ceilingNorm K N), splitAt K N < D.absNorm ∧
      ∃ x ∈ centredBox e N, ∃ y ∈ centredBox e N,
        x ≠ 0 ∧ y ≠ 0 ∧ I*D = Ideal.span {x} ∧ J*D = Ideal.span {y} := by
  have hn : gram e N W I J ≠ 0 := by
    intro he
    simp [gramScale,he] at h
  unfold gram rowGram at hn
  obtain ⟨D,hD,hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have h₁ : longPairs e N W D I ≠ 0 := by intro he; simp [he] at hh
  have h₂ : longPairs e N W D J ≠ 0 := by intro he; simp [he] at hh
  obtain ⟨hd,hi,x,hx,hx',he⟩ := longPairs_nonempty h₁
  obtain ⟨_,hj,y,hy,hy',he'⟩ := longPairs_nonempty h₂
  exact ⟨hi,hj,D,hD,hd,x,hx,y,hy,hx',hy',(mul_comm ..).trans he.symm,
    (mul_comm ..).trans he'.symm⟩

end SarnakK.PrimeClasses.Kai.Vaughan
