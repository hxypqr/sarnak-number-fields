module

public import SarnakK.MixedKDirichlet

/-!
# The frequency selected by a normalized central row

We approximate a multiple of the coefficient of the bounded error by
an integer vector. The corresponding linear phase either sees the unit
displacement coefficient or sees a nontrivial integral horizontal form.
-/

@[expose] public section
noncomputable section
namespace SarnakK.MixedCentral
open scoped BigOperators Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def transposed (W : κ → ι → ℝ) (k : κ → ℤ) (j : ι) :=
  ∑ i, (k i:ℝ)*W i j

def separated (W : κ → ι → ℝ) (N : ℕ) : Prop :=
  ∀ k : κ → ℤ, k ≠ 0 → (∀ i, |(k i:ℝ)| ≤ N+1) →
    2*(N:ℝ) ≤ ‖transposed W k‖

def frequency (a : ι → ℝ) (W : κ → ι → ℝ) (n : ℕ) (k : κ → ℤ) :=
  (n:ℝ) • a + transposed W k

def upper (κ : Type) [Fintype κ] (N : ℕ) (T : ℝ) :=
  (N:ℝ) + (Fintype.card κ:ℝ)*(N+1)*T

theorem sum_bound (a : κ → ℝ) (C : ℝ) (h : ∀ i, |a i| ≤ C) :
    |∑ i, a i| ≤ (Fintype.card κ:ℝ)*C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

theorem transposed_le {W : κ → ι → ℝ} {k : κ → ℤ} {N : ℕ}
    (hk : ∀ i, |(k i:ℝ)| ≤ N+1) :
    ‖transposed W k‖ ≤ (Fintype.card κ:ℝ)*(N+1)*‖W‖ := by
  rw [mul_assoc,pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Real.norm_eq_abs]
  apply sum_bound
  intro i
  rw [abs_mul]
  have hw := (norm_le_pi_norm (W i) j).trans (norm_le_pi_norm W i)
  rw [Real.norm_eq_abs] at hw
  exact mul_le_mul (hk i) hw (abs_nonneg _) (by positivity)

theorem frequency_bounds {a : ι → ℝ} {b : κ → ℝ} {W : κ → ι → ℝ}
    {m n H N : ℕ} {k : κ → ℤ}
    (h : max ‖a‖ ‖b‖ = 1) (hm : 2 ≤ m) (hh : 0 < H) (hn : m ≤ n) (hn' : n ≤ N)
    (hb : ∀ i, |n*b i - (k i:ℝ)| ≤ 1/(H:ℝ))
    (hw : separated W N) :
    (m:ℝ) ≤ ‖frequency a W n k‖ ∧ ‖frequency a W n k‖ ≤ upper κ N ‖W‖ := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast hn
  have hnN : (n:ℝ) ≤ N := by exact_mod_cast hn'
  have hH : 1/(H:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hh
  have ha : ‖a‖ ≤ 1 := (le_max_left _ _).trans_eq h
  have hb' : ‖b‖ ≤ 1 := (le_max_right _ _).trans_eq h
  have hk (i : κ) : |(k i:ℝ)| ≤ N+1 := by
    have hi := (norm_le_pi_norm b i).trans hb'
    rw [Real.norm_eq_abs] at hi
    have hv := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) n)
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← abs_mul] at hv
    simp only [Nat.abs_cast,mul_one] at hv
    have hl := (hb i).trans hH
    rw [abs_le] at hl hv ⊢
    constructor <;> linarith only [hl,hv,hnN]
  have hs : ‖(n:ℝ) • a‖ ≤ N := by
    rw [norm_smul,Real.norm_eq_abs,Nat.abs_cast]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) ha).trans hnN
  refine ⟨?_,(norm_add_le _ _).trans (add_le_add hs (transposed_le hk))⟩
  by_cases hz : k = 0
  · subst k
    have hc : ‖(n:ℝ) • b‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      simpa [Real.norm_eq_abs] using (hb i).trans hH
    have ha' : ‖a‖ = 1 := by
      by_contra he
      have he' := lt_of_le_of_ne ha he
      have he'' : ‖b‖ = 1 := by
        by_contra hh'
        exact (max_lt he' (lt_of_le_of_ne hb' hh')).ne h
      rw [norm_smul,Real.norm_eq_abs,Nat.abs_cast,he'',mul_one] at hc
      linarith
    have hz' : transposed W 0 = 0 := by ext; simp [transposed]
    rw [frequency,hz',add_zero,norm_smul,Real.norm_eq_abs,Nat.abs_cast,ha',mul_one]
    exact hmn
  have hl := hw k hz hk
  have hu := norm_sub_le (frequency a W n k) ((n:ℝ) • a)
  rw [show frequency a W n k - (n:ℝ) • a = transposed W k by
    unfold frequency; abel] at hu
  linarith only [hu,hl,hs,hmn,hnN]

end SarnakK.MixedCentral
