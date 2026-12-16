module

public import SarnakK.MixedKKaiOneStrip

/-!
# The complementary box scale in both Vaughan alternatives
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

def width (N : ℕ) (I : IdlK) := (N:ℝ) / idealRadius I

variable {e : Coordinates K} {W : 𝓞 K → ℂ} {I J T D : Ideal (𝓞 K)}
  {a b u ε : 𝓞 K} {E U : Finset (𝓞 K)} {L : ℝ} {j : ℕ}

theorem width_pos (hn : 0 < N) (hi : I ≠ 0) : 0 < width N I :=
  div_pos (Nat.cast_pos.mpr hn) (idealRadius_pos hi)

theorem width_volume (N : ℕ) (hi : I ≠ 0) :
    width N I ^ dK * weight I = (N:ℝ)^dK := by
  rw [width,div_pow,idealRadius_pow]
  exact div_mul_cancel₀ _ (positive_weight hi).ne'

theorem width_lower (hn : 0 < N) (hi : I ≠ 0)
    (h : weight I ≤ (N:ℝ)^(3*(dK:ℝ)/4)) :
    (N:ℝ)^(1/4:ℝ) ≤ width N I := by
  have hn' := (Nat.cast_pos (α:=ℝ)).mpr hn
  apply le_of_pow_le_pow_left₀ (Module.finrank_pos : 0 < dK).ne' (width_pos hn hi).le
  apply le_of_mul_le_mul_right _ (positive_weight hi)
  rw [width_volume N hi]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hn'.le,← Real.rpow_add hn',
    show (1/4:ℝ)*dK + 3*(dK:ℝ)/4 = (dK:ℝ) by ring,Real.rpow_natCast]

theorem first_width (K : Type) [Field K] [NumberField K] :
    ∀ᶠ N : ℕ in atTop, ∀ I ∈ window K ((splitAt K N)^2),
      (N:ℝ)^(1/4:ℝ) ≤ width N I := by
  have hd : 0 < (Module.finrank ℚ K:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (rpow_gap (show
      (Module.finrank ℚ K:ℝ)/3 < 3*(Module.finrank ℚ K:ℝ)/8 by linarith) 2)]
    with N hn hg I hi
  have h₀ : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h₁ := Real.one_le_rpow h₀ (show 0 ≤ (Module.finrank ℚ K:ℝ)/3 by positivity)
  have hU := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
  have hU' : (splitAt K N:ℝ) ≤ (N:ℝ)^(3*(Module.finrank ℚ K:ℝ)/8) := by
    unfold splitAt
    linarith
  refine width_lower hn (mem_window.mp hi).1 ((Nat.cast_le.mpr (mem_window.mp hi).2).trans ?_)
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hU' 2).trans_eq ?_
  rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat]
  congr 1
  ring

theorem second_width (e : Coordinates K) :
    ∀ᶠ N : ℕ in atTop, ∀ W : 𝓞 K → ℂ, ∀ I J : IdlK,
      0 < gramScale e N W I J → (N:ℝ)^(1/4:ℝ) ≤ width N I := by
  obtain ⟨C,hC,h⟩ := coordinate_norm_cap e
  have hd : 0 < (dK:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (rpow_gap (show
      (dK:ℝ) < 3*(dK:ℝ)/4 + (dK:ℝ)/3 by linarith) C)] with N hn hg W I J hs
  obtain ⟨_,_,D,_,hd',x,hx,_,_,hx',_,he,_⟩ := exists_factor hs
  have hi : I ≠ 0 := left_ne_zero_of_mul (show I*D ≠ 0 by
    rw [he,Ne,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]
    exact hx')
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hb := h N hn'.le x (by
    intro i
    have hh := (mem_centredBox e N x).mp hx i
    rw [Nat.floor_natCast] at hh
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast hh)
  rw [← he,map_mul,Nat.cast_mul] at hb
  have hd'' : (N:ℝ)^((dK:ℝ)/3) ≤ (D.absNorm:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hd'.le)
  refine width_lower hn hi ?_
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn' ((dK:ℝ)/3))
  rw [Real.rpow_add hn',Real.rpow_natCast] at hg
  exact (mul_le_mul_of_nonneg_left hd'' (Nat.cast_nonneg _)).trans (hb.trans hg)

end SarnakK.PrimeClasses.Kai.Vaughan
