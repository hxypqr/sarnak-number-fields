module

public import SarnakK.KaiKDivisorConv
public import SarnakK.PrefixBridgeCount

/-!
# Logarithmic ideal-divisor moments

Both exponents in Kai, Lemma 8.1, follow by induction on m and
partial summation. We include m = 0 and allow every X ≥ 1.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {m X : ℕ} {c : ℝ}

def MomentBound (K : Type) [Field K] [NumberField K] (m : ℕ) (c : ℝ) : Prop :=
  ∀ X : ℕ, 1 ≤ X →
    (∑ I ∈ window K X, tauPow m I) ≤ c*X*(1+Real.log (X:ℝ))^(2^m-1)

theorem MomentBound.partial (h : MomentBound K m c) (hc : 1 ≤ c)
    {Y : ℕ} (hy : 0 < Y) (hle : Y ≤ X) :
    (∑ I ∈ window K Y, tauPow m I) ≤ c*(1+Real.log (X:ℝ))^(2^m-1)*Y := by
  have h₀ := Real.log_nonneg (by exact_mod_cast hy : (1:ℝ) ≤ Y)
  have h₁ := Real.log_le_log (Nat.cast_pos.mpr hy) (Nat.cast_le.mpr hle)
  have hc' := zero_lt_one.trans_le hc
  rw [mul_right_comm]
  exact (h Y hy).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
    (add_le_add_right h₁ _) _) (by positivity))

theorem MomentBound.weighted (h : MomentBound K m c) (hc : 1 ≤ c) (hx : 1 ≤ X) :
    (∑ I ∈ window K X, tauPow m I / I.absNorm) ≤ 2*c*(1+Real.log (X:ℝ))^(2^m) := by
  have h₀ := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  have hc' := zero_lt_one.trans_le hc
  refine (window_weighted (tauPow m) (by positivity) hx
    (fun _ hy he => h.partial hc hy he)).trans_eq ?_
  have he : 2^m-1+1 = 2^m := Nat.sub_add_cancel (by positivity : 0 < 2^m)
  rw [← mul_assoc, mul_assoc (2*c),← pow_succ,he]

theorem MomentBound.succ (h : MomentBound K m c) (hc : 1 ≤ c) :
    MomentBound K (m+1) (2*c*c) := by
  intro X hx
  let L := 1+Real.log (X:ℝ)
  have hl : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one
    (Real.log_nonneg (by exact_mod_cast hx))
  have hc' := zero_lt_one.trans_le hc
  have hterm (I) (hi : I ∈ window K X) :
      tauPow m I * (∑ D ∈ window K (X / I.absNorm), tauPow m D) ≤
      (tauPow m I / I.absNorm) * (c*L^(2^m-1)*X) := by
    have hp := norm_pos (mem_window.mp hi).1
    have hy := Nat.div_pos (mem_window.mp hi).2 hp
    have ht := (h.partial hc hy (Nat.div_le_self _ _)).trans
      (mul_le_mul_of_nonneg_left Nat.cast_div_le (by change 0 ≤ c*L^(2^m-1); positivity))
    exact (mul_le_mul_of_nonneg_left ht (tauPow_nonneg _ _)).trans_eq (by unfold L; ring)
  refine ((tauPow_sum m X).trans (Finset.sum_le_sum hterm)).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (h.weighted hc hx) (by positivity)).trans_eq ?_
  have he : 2^(m+1)-1 = 2^m+(2^m-1) := by
    have : 0 < (2:ℕ)^m := by positivity
    rw [pow_succ]
    omega
  rw [he,pow_add]
  unfold L
  ring

theorem moment_bound (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ MomentBound K m c := by
  induction m with
  | zero =>
    obtain ⟨c,hc,h⟩ := prefix_ideal_count K
    refine ⟨c,hc,fun X hx => ?_⟩
    have hi := h (fun I : ↥(window K X) => I.val) Subtype.val_injective X
      (by exact_mod_cast hx) (fun I => Nat.cast_le.mpr (mem_window.mp I.property).2)
    simpa [tauPow] using hi
  | succ m ih =>
    obtain ⟨c,hc,h⟩ := ih
    exact ⟨_,by nlinarith,h.succ hc⟩

theorem divisor_moments (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ X : ℕ, 1 ≤ X →
      (∑ I ∈ window K X, ((divisors I).card:ℝ)^m) ≤ c * X * (1+Real.log (X:ℝ))^(2^m-1) ∧
      (∑ I ∈ window K X, ((divisors I).card:ℝ)^m / I.absNorm) ≤
        c * (1+Real.log (X:ℝ))^(2^m) := by
  obtain ⟨c,hc,h⟩ := moment_bound K m
  refine ⟨2*c,by linarith,fun X hx => ⟨?_,h.weighted hc hx⟩⟩
  have h₀ := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  exact (h X hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg X)) (by positivity))

end SarnakK.PrimeClasses.Kai.Vaughan
