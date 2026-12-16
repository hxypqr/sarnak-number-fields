module

public import SarnakK.SignBridgeGraphHorizontal
public import SarnakK.SignBridgeGraphSupply

/-!
# Room for all polynomially many horizontal tests and comparison colours
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Horizontal

structure SieveRoom (K : Type) [Field K] [NumberField K]
    (D m Q H count : ℕ) (C : ℝ) : Prop where
  size : 16 ≤ D
  support : ∀ {A₀ b : ℝ} {r : ℕ}, 0 ≤ A₀ → A₀ ≤ D → b ≤ (D:ℝ)^m → r ≤ D^m →
    (A₀*Q)^2 * Horizontal.radius r b ≤ (H:ℝ)/(D:ℝ)^m
  discard : ∀ t : ℕ, t ≤ D^m →
    C * ((8*(t*Module.finrank ℚ K) + 2*Module.finrank ℚ K:ℕ):ℝ) ≤
      ((D:ℝ)^5)⁻¹ * count
  density : ∀ n : ℕ, 0 < n → n ≤ D^m →
    ((D:ℝ)^(m+6))⁻¹ ≤ ((D:ℝ)^5)⁻¹/2/((8*n:ℕ):ℝ)

set_option maxHeartbeats 1700000 in
theorem sieve_room (K : Type) [Field K] [NumberField K] {C : ℝ}
    {D m Q H count : ℕ} (hD : 16 ≤ D) (hc : C ≤ D) (hd : 10*Module.finrank ℚ K ≤ D)
    (hq : D^(3+m*3) ≤ Q) (hh : Q^20 ≤ H) (ht : D^(m+7) ≤ count) :
    SieveRoom K D m Q H count C := by
  have hD' : 16 ≤ (D:ℝ) := by exact_mod_cast hD
  have h₁ : 1 ≤ (D:ℝ) := by linarith
  have h₂ := zero_lt_one.trans_le h₁
  have hp := one_le_pow₀ h₁ (n := m)
  refine ⟨hD,?_,?_,?_⟩
  · intro A₀ b r ha ha' hb hr
    have hq' : (D:ℝ)^3*((D:ℝ)^m)^3 ≤ Q := by
      rw [← pow_mul,← pow_add]
      exact_mod_cast hq
    have hv : 1 ≤ (Q:ℝ) := (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ h₁) (one_le_pow₀ hp)).trans hq'
    have hh' : (Q:ℝ)^3 ≤ H := (pow_le_pow_right₀ hv (by decide : 3 ≤ 20)).trans
      (by exact_mod_cast hh)
    have hr' : (r:ℝ) ≤ (D:ℝ)^m := by exact_mod_cast hr
    have hrad : Horizontal.radius r b ≤ (D:ℝ)*((D:ℝ)^m)^2 := by
      unfold Horizontal.radius
      refine (add_le_add_left (mul_le_mul (by gcongr : 4*b+1 ≤ 4*(D:ℝ)^m+1)
        hr' (Nat.cast_nonneg _) (by positivity)) 1).trans ?_
      nlinarith only [mul_le_mul_of_nonneg_right hD' (sq_nonneg ((D:ℝ)^m)),hp,sq_nonneg ((D:ℝ)^m-1)]
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hh'
    calc
      _ ≤ ((D:ℝ)*Q)^2 * ((D:ℝ)*((D:ℝ)^m)^2) * (D:ℝ)^m := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (mul_le_mul_of_nonneg_left hrad (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
      _ = (D:ℝ)^3*((D:ℝ)^m)^3 * (Q:ℝ)^2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hq' (sq_nonneg _)).trans_eq (by ring)
  · intro t h
    have hw : (8*(t*Module.finrank ℚ K) + 2*Module.finrank ℚ K:ℕ) ≤ D^m*D := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ hd)
      have h₃ := Nat.mul_le_mul_right (Module.finrank ℚ K) h
      have h₄ := Nat.le_mul_of_pos_left (Module.finrank ℚ K)
        (one_le_pow₀ (by omega : 1 ≤ D) (n := m))
      linarith only [h₃,h₄]
    rw [le_inv_mul_iff₀ (by positivity)]
    refine le_trans ?_ (Nat.cast_le.mpr ht)
    rw [Nat.cast_pow]
    have hw' : ((8*(t*Module.finrank ℚ K)+2*Module.finrank ℚ K:ℕ):ℝ) ≤ (D:ℝ)^m*D :=
      by exact_mod_cast hw
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hc hw' (Nat.cast_nonneg _) h₂.le)
      (by positivity : 0 ≤ (D:ℝ)^5)).trans_eq ?_
    rw [pow_add]
    ring
  intro n hn hn'
  have hn₁ : (n:ℝ) ≤ (D:ℝ)^m := by exact_mod_cast hn'
  have hn₂ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  push_cast
  rw [pow_add]
  field_simp
  nlinarith only [hn₁,mul_le_mul_of_nonneg_right hD' (by positivity : 0 ≤ (D:ℝ)^m)]

end SarnakK.PrimeTransfer.MarkGraph
