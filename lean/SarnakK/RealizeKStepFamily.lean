module

public import SarnakK.RealizeKStepCount

/-!
# Derivative correlations and biased additive quadruples at every order

A lower-order inverse input may be any class of test words on the
integers. The conclusion records actual shifts, true interval overlaps,
and quantitative bias for many of the additive quadruples.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Step

variable {N k z : ℕ} {δ ε : ℝ} {f : ℤ → ℝ} {P : (ℤ → ℂ) → Prop}

structure IntegerFamily (N : ℕ) (f : ℤ → ℝ) (P : (ℤ → ℂ) → Prop)
    (δ ε : ℝ) (A : Finset ℤ) (W : ℤ → ℤ → ℂ) : Prop where
  shifts : A ⊆ differences N
  many : δ * N ≤ (A.card:ℝ)
  words : ∀ i ∈ A, P (W i)
  bound : ∀ i ∈ A, ∀ n ∈ positiveInterval N, ‖W i n‖ ≤ 1
  corr : ∀ i ∈ A, ε ≤ ‖𝔼 n ∈ positiveInterval N, (delta N f i n:ℂ) * W i n‖
  quadruples : biasThreshold δ ε * (N:ℝ)^3 ≤ ((biased N A W (biasThreshold δ ε)).card:ℝ)

variable [NeZero N]

theorem Family.integers {H : Finset (G N)} {w : G N → ℤ → ℂ}
    (F : Family N f δ ε H w) (hf : ∀ n ∈ positiveInterval N, |f n| ≤ 1)
    (hd : 0 < δ) (he : 0 < ε) (hw : ∀ h ∈ H, P (w h)) :
    IntegerFamily N f P δ ε (H.image shift) (w ∘ modMap N) := by
  have hmem (i : ℤ) (hi : i ∈ H.image shift) : i ∈ differences N ∧ modMap N i ∈ H := by
    obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨(shift_valid (F.valid _ hh)).1,by rwa [(shift_valid (F.valid _ hh)).2]⟩
  refine ⟨fun i hi => (hmem i hi).1,?_,fun i hi => hw _ (hmem i hi).2,
    fun i hi => F.bound _ (hmem i hi).2,?_,F.many_quadruples hf hd he⟩
  · have hi : Set.InjOn shift (H : Set (G N)) := by
      intro h hh k hk e
      exact (shift_valid (F.valid h hh)).2.symm.trans
        ((congrArg (modMap N) e).trans (shift_valid (F.valid k hk)).2)
    rw [Finset.card_image_of_injOn hi]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hd.le) F.many
    exact Nat.cast_le.mpr (by change N ≤ Fintype.card (ZMod (2*N)); rw [ZMod.card]; omega)
  intro i hi
  have hc := F.corr _ (hmem i hi).2
  rwa [shift_mod (hmem i hi).1] at hc

theorem from_lower (hf : ∀ n ∈ positiveInterval N, |f n| ≤ 1)
    (hd : 0 < δ) (he : 0 < ε) (hu : 2*δ ≤ gowersPower (k+1) (cyclic N f))
    (hinv : ∀ u : ℤ → ℝ, (∀ n ∈ positiveInterval N, |u n| ≤ 1) →
      δ ≤ boxUniformity (positiveInterval N) (k+1) u →
      ∃ w : ℤ → ℂ, P w ∧ (∀ n ∈ positiveInterval N, ‖w n‖ ≤ 1) ∧
        ε ≤ ‖𝔼 n ∈ positiveInterval N, (u n:ℂ) * w n‖) :
    ∃ A W, IntegerFamily N f P δ ε A W := by
  obtain ⟨H,hH,hb⟩ := many_shifts hf hd hu
  choose! w hw h1 hc using fun h hh =>
    hinv _ (delta_bound hf (shift h)) (hb h hh).2
  have h : Family N f δ ε H w := ⟨hH,fun k hk => (hb _ hk).1,h1,hc⟩
  exact ⟨_,_,h.integers hf hd he hw⟩

def shiftCost (k z : ℕ) : ℕ := (4*z)^(2^(k+2))

theorem shiftCost_pos (k : ℕ) (hz : 0 < z) : 0 < shiftCost k z := by
  unfold shiftCost
  positivity

theorem interval_from_lower (hz : 0 < z) (hf : ∀ n ∈ positiveInterval N, |f n| ≤ 1)
    (he : 0 < ε) (hu : (z:ℝ)⁻¹/2 ≤ boxUniformity (positiveInterval N) (k+2) f)
    (hinv : ∀ u : ℤ → ℝ, (∀ n ∈ positiveInterval N, |u n| ≤ 1) →
      (shiftCost k z:ℝ)⁻¹/2 ≤ boxUniformity (positiveInterval N) (k+1) u →
      ∃ w : ℤ → ℂ, P w ∧ (∀ n ∈ positiveInterval N, ‖w n‖ ≤ 1) ∧
        ε ≤ ‖𝔼 n ∈ positiveInterval N, (u n:ℂ) * w n‖) :
    ∃ A W, IntegerFamily N f P ((shiftCost k z:ℝ)⁻¹/2) ε A W := by
  have := shiftCost_pos k hz
  refine from_lower hf (by positivity) he ?_ hinv
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),shiftCost,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_ofNat,← inv_pow]
  exact cyclic_lower hz hu

end SarnakK.Hecke.CoordinateInverse.Step
