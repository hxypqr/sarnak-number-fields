module

public import SarnakK.MixedKKaiConvolution
public import SarnakK.KaiKDivisorAbel

/-!
# Divisor moments via finite ideal convolution

Every divisor of a product splits into a divisor of each factor.
One more power of the divisor function can therefore be bounded by
a convolution of two copies of the old power.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {I D C : Ideal (𝓞 K)} {X : ℕ}
local notation "IdlK" => Ideal (𝓞 K)

theorem divisors_mul (hi : I ≠ 0) (hd : D ≠ 0) :
    (divisors (I*D)).card ≤ (divisors I).card * (divisors D).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_surjOn (fun a => a.1*a.2)
  intro J hj
  obtain ⟨A,B,ha,hb,he⟩ := DecompositionMonoid.primal J
    ((mem_divisors (mul_ne_zero hi hd)).mp hj)
  exact ⟨(A,B),Finset.mem_product.mpr ⟨(mem_divisors hi).mpr ha,
    (mem_divisors hd).mpr hb⟩,he.symm⟩

def tauPow (m : ℕ) (I : IdlK) : ℝ := ((divisors I).card:ℝ)^m

theorem tauPow_nonneg (m : ℕ) (I : IdlK) : 0 ≤ tauPow m I := by
  unfold tauPow
  positivity

theorem tauPow_mul (m : ℕ) (hi : I ≠ 0) (hd : D ≠ 0) :
    tauPow m (I*D) ≤ tauPow m I * tauPow m D := by
  unfold tauPow
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast divisors_mul hi hd) _

theorem tauPow_conv (m : ℕ) (hc : C ∈ window K X) :
    tauPow (m+1) C ≤ dconv X (tauPow m) (tauPow m) C := by
  have he : tauPow (m+1) C = ∑ D ∈ divisors C, tauPow m C := by
    rw [Finset.sum_const,nsmul_eq_mul,tauPow,pow_succ,mul_comm,tauPow]
  rw [he,← divisor_sum hc,dconv]
  refine Finset.sum_le_sum fun I hi => ?_
  by_cases hd : I ∣ C
  · rw [ite_eq_left hd]
    obtain ⟨D,rfl⟩ := hd
    rw [conv_row hc _ _ hi rfl]
    exact tauPow_mul m (mem_window.mp hi).1
      (right_ne_zero_of_mul (mem_window.mp hc).1)
  rw [ite_eq_right hd,conv_empty hd]

theorem window_pair (hi : I ∈ window K X) (D : IdlK) :
    I * D ∈ window K X ↔ D ∈ window K (X / I.absNorm) := by
  obtain ⟨hi,_⟩ := mem_window.mp hi
  rw [mem_window,mem_window,map_mul,Nat.le_div_iff_mul_le (norm_pos hi),mul_comm D.absNorm]
  rw [mul_ne_zero_iff,and_iff_right hi]

theorem window_conv (f g : IdlK → ℝ) (X : ℕ) :
    (∑ C ∈ window K X, dconv X f g C) =
      ∑ I ∈ window K X, f I * ∑ D ∈ window K (X / I.absNorm), g D := by
  unfold dconv
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I hi => ?_
  have he : window K (X / I.absNorm) =
      (window K X).filter (fun D => I*D ∈ window K X) := by
    ext D
    rw [Finset.mem_filter,window_pair hi]
    exact ⟨fun h => ⟨window_mono (Nat.div_le_self _ _) h,h⟩,And.right⟩
  rw [he,Finset.sum_comm,Finset.mul_sum,Finset.sum_filter]
  refine Finset.sum_congr rfl fun D _ => ?_
  exact Finset.sum_ite_eq _ _ (fun _ => f I * g D)

theorem tauPow_sum (m X : ℕ) :
    (∑ I ∈ window K X, tauPow (m+1) I) ≤
      ∑ I ∈ window K X, tauPow m I * ∑ D ∈ window K (X / I.absNorm), tauPow m D := by
  rw [← window_conv]
  exact Finset.sum_le_sum fun _ hi => tauPow_conv m hi

end SarnakK.PrimeClasses.Kai.Vaughan
