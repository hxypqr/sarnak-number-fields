module

public import SarnakK.PlaneKLieWitness
public import SarnakK.KaiKInterval

/-!
# Reduction to the nilsequence inverse theorem on [1,N]

Reference: Leng, Sah and Sawhney, arXiv:2402.17994v3, Theorem 1.2,
with Definitions 1.1, 2.5, 3.1, 3.3, 3.4 and 3.5.

The input is expressed in logarithmic coordinates using a universal
rational BCH series at each fixed degree. It asks for a polynomial
orbit, a scalar Lipschitz observable on the quotient and one correlation.
The bound uses a common exponent for the logarithm of the complexity
and for the dimension. The existence of such correlations is still an
explicit hypothesis.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open scoped Classical BigOperators

namespace CoordinateInverse.Lie

def InverseAt (s c : ℕ) (T : Series) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 →
    ∀ N M : ℕ, [NeZero M] → 0 < N → 2^(s+1)*N ≤ M →
      ∀ f : ℤ → ℂ, (∀ n ∈ positiveInterval N, ‖f n‖ ≤ 1) →
        δ ≤ intervalNorm N M s f → Correlation T s c N δ f

theorem InverseAt.real {s c : ℕ} {T : Series} (h : InverseAt s c T)
    {z N : ℕ} (hz : 0 < z) (hN : 0 < N) {f : ℤ → ℝ}
    (hf : ∀ n ∈ positiveInterval N, |f n| ≤ 1)
    (hu : (z:ℝ)⁻¹/2 ≤ boxUniformity (positiveInterval N) (s+1) f) :
    Correlation T s c N (threshold z) (fun n => (f n:ℂ)) := by
  obtain ⟨hd,hd',hl⟩ := threshold_bounds hz
  let M := 2^(s+1)*N
  let _ : NeZero M := ⟨by unfold M; positivity⟩
  have hm : 2*N ≤ M := Nat.mul_le_mul_right N (Nat.le_self_pow (by omega) _)
  refine h _ hd hd' N M hN le_rfl _ (fun n hn => ?_) ?_
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using
      (show ‖(f n:ℝ)‖ ≤ 1 by rw [Real.norm_eq_abs]; exact hf n hn)
  rw [interval_norm_eq hN hm]
  exact hl.trans hu

theorem InverseAt.filtered {s c : ℕ} {T : Series} (h : InverseAt s c T) (hs : 0 < s) :
    FilteredAt (s+1) s (outputIndex T s c) := by
  intro z hz
  refine ⟨step_le_budget T s c z,?_⟩
  intro N hN f hf hu
  exact (h.real hz (lt_of_lt_of_le (by decide : 0 < 2)
    ((budget_two _ _).trans hN)) hf hu).coordinate hs

end CoordinateInverse.Lie

open CoordinateInverse.Lie

def NilsequenceInverse : Prop :=
  ∀ s : ℕ, 0 < s → ∃ (c : ℕ) (T : Series), InverseAt s c T

theorem NilsequenceInverse.filtered (h : NilsequenceInverse) : FilteredInverse := by
  intro n
  obtain ⟨c,T,hc⟩ := h (n+1) (Nat.succ_pos n)
  exact ⟨n+1+1,by omega,n+1,outputIndex T (n+1) c,hc.filtered (Nat.succ_pos n)⟩

end SarnakK.Hecke
