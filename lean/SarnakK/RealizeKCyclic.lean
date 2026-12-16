module

public import SarnakK.RealizeKFourier

/-!
# From an interval box norm to cyclic correlations

The cyclic ambient group has twice the length of the positive interval.
Consequently extension by zero loses exactly a factor two on a Fourier
coefficient, and at most a factor two on a rooted Gowers norm.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse
open scoped Classical BigOperators ComplexConjugate

variable {N z k : ℕ} {f : ℤ → ℝ}

def modMap (N : ℕ) := (Int.castRingHom (ZMod (2*N))).toAddMonoidHom

theorem positive_card (N : ℕ) : (positiveInterval N).card = N := by
  simp [positiveInterval]

theorem preserved (N : ℕ) : PreservesDiff (positiveInterval N) (modMap N) := by
  intro x hx y hy z hz w hw he
  simp only [positiveInterval,Finset.mem_Icc] at hx hy hz hw
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x-y) (z-w) (2*N)).mp he
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))).symm

def cyclic (N : ℕ) (f : ℤ → ℝ) :=
  extendZero (positiveInterval N) (modMap N) (fun x => (f x:ℂ))

theorem cyclic_bound (hf : ∀ n ∈ positiveInterval N, |f n| ≤ 1) : ∀ x, ‖cyclic N f x‖ ≤ 1 :=
  extendZero_norm_le (fun n => (f n:ℂ)) (fun n hn => by simpa using hf n hn)

variable [NeZero N]

theorem cyclic_lower (hz : 0 < z)
    (hu : (z:ℝ)⁻¹/2 ≤ boxUniformity (positiveInterval N) (k+1) f) :
    ((4*z:ℝ)⁻¹)^(2^(k+1):ℕ) ≤ gowersPower k (cyclic N f) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
  have he := zero_extension_lower (preserved N) k f
  rw [positive_card,ZMod.card,Nat.cast_mul,Nat.cast_ofNat,
    show (N:ℝ)/(2*N) = 1/2 by field_simp] at he
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) he
  exact (show (4*z:ℝ)⁻¹ = 1/2*((z:ℝ)⁻¹/2) by ring).trans_le
    (mul_le_mul_of_nonneg_left hu (by norm_num))

theorem cyclic_coefficient (f : ℤ → ℝ) (χ : AddChar (ZMod (2*N)) ℂ) :
    coefficient (cyclic N f) χ =
      (𝔼 n ∈ positiveInterval N, (f n:ℂ)*χ (modMap N n))/2 := by
  let g (n : ℤ) := (f n:ℂ) * χ (modMap N n)
  have he (x : ZMod (2*N)) : cyclic N f x * χ x =
      extendZero (positiveInterval N) (modMap N) g x := by
    by_cases hx : ∃ n ∈ positiveInterval N, modMap N n = x
    · obtain ⟨n,hn,rfl⟩ := hx
      unfold cyclic
      rw [extendZero_apply (preserved _) _ hn,extendZero_apply (preserved _) _ hn]
    simp [cyclic,extendZero,hx]
  simp only [coefficient,he,Finset.card_univ,extendZero_sum (preserved N),
    Finset.expect_eq_sum_div_card,positive_card,ZMod.card,Nat.cast_mul,Nat.cast_ofNat]
  change (∑ n ∈ positiveInterval N, g n) / _ = (∑ n ∈ positiveInterval N, g n) / _ / _
  ring

end SarnakK.Hecke.CoordinateInverse
