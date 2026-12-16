module

public import SarnakK.RealizeKStepDerivatives

/-!
# Masking test words on the true overlap of two intervals

The masked word is one-bounded on the ambient cyclic group. Testing
the cyclic derivative against it gives exactly half the corresponding
correlation on the original integer interval.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Step

variable {N : ℕ} {H : Finset (G N)} {w : G N → ℤ → ℂ} {h x : G N}
  {f : ℤ → ℝ} {δ ε : ℝ}

structure Family (N : ℕ) [NeZero N] (f : ℤ → ℝ) (δ ε : ℝ)
    (H : Finset (G N)) (w : G N → ℤ → ℂ) : Prop where
  many : δ * Fintype.card (G N) ≤ (H.card:ℝ)
  valid : ∀ h ∈ H, Step.valid h
  bound : ∀ h ∈ H, ∀ n ∈ positiveInterval N, ‖w h n‖ ≤ 1
  corr : ∀ h ∈ H, ε ≤ ‖𝔼 n ∈ positiveInterval N, (delta N f (shift h) n:ℂ) * w h n‖

def mask (H : Finset (G N)) (w : G N → ℤ → ℂ) (h x : G N) : ℂ :=
  if h ∈ H ∧ inside x ∧ inside (x+h) then w h (point x) else 0

theorem mask_support (hx : mask H w h x ≠ 0) : h ∈ H ∧ inside x ∧ inside (x+h) :=
  of_not_not fun hn => hx (ite_eq_right hn)

variable [NeZero N]

theorem Family.mask_bound (F : Family N f δ ε H w) (h x : G N) : ‖mask H w h x‖ ≤ 1 := by
  unfold mask
  split
  next hx => exact F.bound h hx.1 _ (point_inside hx.2.1).1
  simp

theorem Family.mask_corr (F : Family N f δ ε H w) (hh : h ∈ H) :
    (𝔼 x, multiplicativeDiff (cyclic N f) h x * mask H w h x) =
      (𝔼 n ∈ positiveInterval N, (delta N f (shift h) n:ℂ) * w h n)/2 := by
  rw [← extend_average (N := N)]
  refine Finset.expect_congr rfl fun x _ => ?_
  by_cases hi : inside x
  · obtain ⟨n,hn,rfl⟩ := hi
    rw [delta_cyclic f (F.valid h hh),cyclic,extendZero_apply (preserved N) _ hn,
      extendZero_apply (preserved N) _ hn,mask,point_mod hn]
    by_cases he : inside (modMap N n + h)
    · rw [ite_eq_left ⟨hh,⟨n,hn,rfl⟩,he⟩]
    have hm := mt (inside_mod_add hn (F.valid h hh)).mpr he
    rw [delta,ite_eq_right hm,Complex.ofReal_zero,zero_mul,zero_mul]
  rw [mask,ite_eq_right (fun hc => hi hc.2.1),mul_zero,extendZero]
  unfold inside at hi
  rw [dite_eq_right hi]

theorem Family.mask_large (F : Family N f δ ε H w) (hh : h ∈ H) :
    ε/2 ≤ ‖𝔼 x, multiplicativeDiff (cyclic N f) h x * mask H w h x‖ := by
  rw [F.mask_corr hh,norm_div,Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (F.corr _ hh) (by norm_num)

end SarnakK.Hecke.CoordinateInverse.Step
