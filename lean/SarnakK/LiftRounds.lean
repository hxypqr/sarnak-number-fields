module

public import SarnakK.LiftSurvival
public import SarnakK.DeletionRounds

/-!
# Simultaneous control through a finite sequence of deletions

All later regions are measured relative to the original kernel. The
two degree thresholds and the path floor are halved only once.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type} [Fintype V]

theorem lift_rounds {m t₀ t C ε δ b σ β : ℝ} {J : ℕ}
    (hm : 0 ≤ m) (ht : 0 < t) (ht₀ : t ≤ t₀)
    (hc : 0 ≤ C) (hδ : 0 ≤ δ) (hε : 8 * C * ε ≤ t) (hb : 8 * C * b ≤ t)
    (hgap : 4 * ((J : ℝ) * δ) + t * m ≤ t * b)
    (hsize : 4 * ((J : ℝ) * δ) ≤ t * (t₀ / 2))
    (hsmall : 16 * ((J : ℝ) * δ + 2 * (4 * ((J : ℝ) * δ) / t)) ≤ β)
    (T : ℕ → V → V → ℝ) (E : V → V → ℝ)
    (hs : ∀ x y, T 0 x y = T 0 y x) (hr : ∀ x, (m * ∑ y, T 0 x y) ≤ 1)
    (hp : ∀ k ≤ J, ∀ x y, 0 ≤ T k x y)
    (hdec : ∀ k < J, ∀ x y, T (k + 1) x y ≤ T k x y)
    (hstep : ∀ k < J, externalLoss m (T k) (T (k + 1)) ≤ δ)
    (hdom : ∀ x y, T 0 x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ C * ε * (m * ∑ x, f x ^ 2))
    {U W : Finset V} {Z : ℕ → Finset V}
    (h : LiftRegion m σ t₀ t (3 / 4 * β) (T 0) U W Z) :
    ∃ R : ℕ → Finset V, (∀ k, R k ⊆ Z 4) ∧ (∀ j k, j ≤ k → R j ⊆ R k) ∧
      (∀ k ≤ J, t * mass m (R k) ≤ 4 * ((k : ℝ) * δ)) ∧
      (∀ k ≤ J, LiftRegion m σ (t₀ / 2) (t / 2) (β / 2) (cutAway (T k) (R k))
        (U \ R k) (W \ R k) (fun i => Z i \ R k)) := by
  obtain ⟨R,hsub,hinc,hbound,hrows,_⟩ :=
    finite_peeling_rounds hm ht hc hδ hε hb hgap T E hp hdec hstep hdom hE (Z 4)
  refine ⟨R,hsub,hinc,hbound,?_⟩
  intro k hk
  have hkδ : (k : ℝ) * δ ≤ (J : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hδ
  have hmass : t * mass m (R k) ≤ 4 * ((J : ℝ) * δ) := by
    linarith only [hbound k hk, hkδ]
  exact surviving_region hm ht ht₀ (T 0) (T k) hs hr (hp k hk)
    (decreasing_on_rounds T hdec 0 k (Nat.zero_le k) hk)
    ((externalLoss_le T hstep k hk).trans hkδ) h (R k) (hrows k hk) hmass hsize hsmall

end SarnakK.RobustSet
