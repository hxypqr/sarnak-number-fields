module

public import SarnakK.MixedKKaiCutoffRoom
public import SarnakK.MixedKKaiBoundary

/-!
# Error accounting for the truncated sieve and the Euler tail
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


theorem class_volume_le (e : Coordinates K) (w : ℕ) (b : CubeSpace (𝓞 K) m)
    {N : ℕ} (hN : 0 < N) :
    volume.real (classBody e w b N) ≤
      volume.real (cubeBody dK m) * (classScale N:ℝ)^(dK*(m+1)) := by
  have hq : (1:ℝ) ≤ classModulus w := by exact_mod_cast (classModulus_pos w)
  rw [classBody,Nat.floor_natCast,affineBody_volume _ (by linarith) (by positivity)]
  refine mul_le_mul (div_le_self measureReal_nonneg (one_le_pow₀ hq))
    (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) measureReal_nonneg
  rw [classScale,Nat.floor_natCast]
  exact_mod_cast (by omega : N ≤ 3*N)

theorem combine_errors {M Z V W T U E : ℝ}
    (hV : 0 ≤ V) (hW : |W| ≤ 1)
    (hs : |Z-V*W| ≤ V*U) (ht : |T-1| ≤ E) :
    |M*Z-M*(V*W)*T| ≤ |M| * (V * (U+E)) := by
  have he : 0 ≤ E := (abs_nonneg _).trans ht
  rw [mul_assoc M,← mul_sub,abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [mul_add]
  refine (abs_sub_le _ (V*W) _).trans (add_le_add hs ?_)
  rw [abs_sub_comm,← mul_sub_one,abs_mul,abs_mul,abs_of_nonneg hV]
  exact mul_le_mul (mul_le_of_le_one_right hV hW) ht (abs_nonneg _) hV

theorem absorb_cost {B C J L D V M δ E H : ℝ} (k j A : ℕ)
    (_hB : 0 ≤ B) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hL : 1 ≤ L)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hV' : V ≤ B*D)
    (hM : |M| ≤ L^k)
    (hδ : δ ≤ (L^(k+j+A+1))⁻¹) (hE : E ≤ L^j*(L^(k+j+A+1))⁻¹)
    (hH : H ≤ C*(L^(k+j+A+1))⁻¹)
    (hlarge : B*(J+2+C) ≤ L) :
    |M| * (V * (J*δ + 2*E + H)) ≤ (L^A)⁻¹ * D := by
  let R := (L^(k+j+A+1))⁻¹
  have hL₀ := zero_lt_one.trans_le hL
  have hR : 0 ≤ R := by unfold R; positivity
  have hj : 1 ≤ L^j := one_le_pow₀ hL
  have he : J*δ+2*E+H ≤ (J+2+C)*L^j*R := by
    have hr : R ≤ L^j*R := le_mul_of_one_le_left hR hj
    have h₁ := mul_le_mul_of_nonneg_left (hδ.trans hr) hJ
    have h₂ : H ≤ C*(L^j*R) := hH.trans (mul_le_mul_of_nonneg_left hr hC)
    change E ≤ L^j*R at hE
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hV)
    (abs_nonneg _)) ?_
  refine le_trans (mul_le_mul hM (mul_le_mul_of_nonneg_right hV' (by positivity))
    (by positivity) (by positivity)) ?_
  calc
    _ = B*(J+2+C) * (L^k * L^j * R * D) := by ring
    _ ≤ L * (L^k * L^j * R * D) :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = (L^A)⁻¹ * D := by
      unfold R
      rw [pow_add,pow_add,pow_add,pow_one]
      field_simp

theorem absorb_sieve_at {B C J D V M F : ℝ} {N R : ℕ} (k j A : ℕ)
    (_hB : 0 ≤ B) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hN : 0 < N)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hV' : V ≤ B*D)
    (hL : 1 ≤ Real.log (N:ℝ)) (hM : |M| ≤ Real.log (N:ℝ)^k)
    (hF : F ≤ Real.log (N:ℝ)^j)
    (hQ : Real.log (N:ℝ)^(k+j+A+1) ≤ cutoff R)
    (hδ : truncation R * Real.log (N:ℝ)^(k+j+A+1) ≤ N)
    (hlarge : B*(J+2+C) ≤ Real.log (N:ℝ)) :
    |M| * (V * (J*(truncation R/N) + 2*F / (2:ℝ)^depth R + C / cutoff R)) ≤
      (Real.log (N:ℝ)^A)⁻¹ * D := by
  have hl := zero_lt_one.trans_le hL
  have he : (2:ℝ)^depth R = cutoff R := by simp [cutoff]
  rw [he,mul_div_assoc]
  refine absorb_cost k j A _hB hC hJ hL hD hV hV' hM ?_ ?_ ?_ hlarge
  · rw [← one_div]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hδ)
  · rw [← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right hF (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hQ)
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hC (by positivity) hQ

theorem absorb_sieve {B C J D V M F : ℝ} {N : ℕ} (k j A : ℕ)
    (_hB : 0 ≤ B) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hN : 0 < N)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hV' : V ≤ B*D)
    (hL : 1 ≤ Real.log (N:ℝ)) (hM : |M| ≤ Real.log (N:ℝ)^k)
    (hF : F ≤ Real.log (N:ℝ)^j)
    (hQ : Real.log (N:ℝ)^(k+j+A+1) ≤ cutoff N)
    (hδ : truncation N * Real.log (N:ℝ)^(k+j+A+1) ≤ N)
    (hlarge : B*(J+2+C) ≤ Real.log (N:ℝ)) :
    |M| * (V * (J*(truncation N/N) + 2*F / (2:ℝ)^depth N + C / cutoff N)) ≤
      (Real.log (N:ℝ)^A)⁻¹ * D :=
  absorb_sieve_at (R:=N) k j A _hB hC hJ hN hD hV hV' hL hM hF hQ hδ hlarge

end SarnakK.PrimeClasses.Kai
