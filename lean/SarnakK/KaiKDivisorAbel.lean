module

public import SarnakK.MixedKKaiIdeal

/-!
# Finite partial summation over integral ideals

A linear majorant for every partial sum through X gives a logarithmic
bound for the sum weighted by reciprocal norm.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "IdlK" => Ideal (𝓞 K)

theorem window_mono {X Y : ℕ} (h : X ≤ Y) : window K X ⊆ window K Y := by
  intro I hi
  obtain ⟨hi,hn⟩ := mem_window.mp hi
  exact mem_window.mpr ⟨hi,hn.trans h⟩

theorem window_zero (K : Type) [Field K] [NumberField K] : window K 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro I hi
  obtain ⟨hi,hn⟩ := mem_window.mp hi
  exact (norm_pos hi).not_ge hn

theorem window_difference (f : IdlK → ℝ) (n : ℕ) :
    (∑ I ∈ window K (n+1), f I / I.absNorm) - (∑ I ∈ window K n, f I / I.absNorm) =
      ((∑ I ∈ window K (n+1), f I) - (∑ I ∈ window K n, f I)) / (n+1:ℝ) := by
  rw [← Finset.sum_sdiff_eq_sub (window_mono (Nat.le_succ n)),
    ← Finset.sum_sdiff_eq_sub (window_mono (Nat.le_succ n)),Finset.sum_div]
  refine Finset.sum_congr rfl fun I hi => ?_
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨h₀,h₁⟩ := mem_window.mp hi
  have he := not_le.mp (show ¬ I.absNorm ≤ n from fun h => hn (mem_window.mpr ⟨h₀,h⟩))
  rw [show I.absNorm = n+1 by omega,Nat.cast_succ]

private theorem correction {S C y : ℝ} (hy : 0 < y) (hc : 0 ≤ C) (hs : S ≤ C*y) :
    S/y ≤ S/(y+1) + C*y⁻¹ := by
  have h : S ≤ C*(y+1) := hs.trans (mul_le_mul_of_nonneg_left (by linarith) hc)
  field_simp
  linarith only [h]

theorem window_abel (f : IdlK → ℝ) {C : ℝ} (hc : 0 ≤ C) (X : ℕ)
    (h : ∀ n : ℕ, 0 < n → n ≤ X → ∑ I ∈ window K n, f I ≤ C*n) :
    (∑ I ∈ window K X, f I / I.absNorm) ≤
      (∑ I ∈ window K X, f I) / ((X:ℝ)+1) + C * (_root_.harmonic X:ℝ) := by
  induction X with
  | zero => simp [window_zero]
  | succ n ih =>
    have hi := ih fun k hk hk' => h k hk (hk'.trans (Nat.le_succ _))
    have hd := window_difference f n
    have hs := h (n+1) (Nat.succ_pos _) le_rfl
    rw [Nat.cast_succ] at hs
    have he := correction (by positivity) hc hs
    rw [Nat.cast_succ,harmonic_succ]
    push_cast
    rw [sub_div] at hd
    linarith only [hi,hd,he]

theorem window_weighted (f : IdlK → ℝ) {C : ℝ} (hc : 0 ≤ C) {X : ℕ} (hx : 0 < X)
    (h : ∀ n : ℕ, 0 < n → n ≤ X → ∑ I ∈ window K n, f I ≤ C*n) :
    (∑ I ∈ window K X, f I / I.absNorm) ≤ 2*C*(1+Real.log (X:ℝ)) := by
  have hl : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  refine (window_abel f hc X h).trans ?_
  have hs : (∑ I ∈ window K X, f I) / ((X:ℝ)+1) ≤ C := by
    rw [div_le_iff₀ (by positivity)]
    exact (h X hx le_rfl).trans (mul_le_mul_of_nonneg_left (by linarith) hc)
  linarith only [hs,mul_le_mul_of_nonneg_left (harmonic_le_one_add_log X) hc,mul_nonneg hc hl]

end SarnakK.PrimeClasses.Kai.Vaughan
