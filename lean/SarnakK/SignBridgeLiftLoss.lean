module

public import SarnakK.SignBridgeLiftRetain

/-!
# Uniform loss as a fraction of the labelled graph volume
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

/-- The three intensive losses, before the weak and strong
correspondence fractions are chosen. -/
structure LossBounds (N W k m r t b d : ℕ) (ε : ℝ) : Prop where
  size : 0 < r
  pos : 0 < t
  cap : t ≤ N
  overlap : 2*((m:ℝ)*k) ≤ ε*r
  marks : (b:ℝ)*d ≤ ε*N
  count : 132*N*((W:ℝ)+1)^2*k ≤ ε*(t:ℝ)^2

variable {m r t b d : ℕ} {ε a : ℝ}

theorem CoverList.bad_bound (D : CoverList R r k m)
    (hr : 0 < r) (he : 2*((m:ℝ)*k) ≤ ε*r) :
    (D.bad.card:ℝ) ≤ ε*Fintype.card V*Fintype.card P := by
  have hh := D.terminal.small
  unfold Point at hh
  rw [Fintype.card_prod] at hh
  have h₁ : (D.bad.card:ℝ)*r ≤ 2*(Fintype.card V*Fintype.card P:ℝ)*(m*k:ℝ) :=
    by exact_mod_cast hh
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hr)
  linarith only [h₁,mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (Fintype.card V*Fintype.card P:ℝ))]

theorem Frame.transport_loss (h : Frame G χ R L W k J)
    (he : LossBounds (Fintype.card P) W k m r t b d ε) (c : P) :
    ((uncounted G R t c).card:ℝ) ≤ ε * Fintype.card V * (Fintype.card P:ℝ)^2 := by
  have h₁ : ((uncounted G R t c).card:ℝ)*t^2 ≤
      132*Fintype.card V*(Fintype.card P:ℝ)^3*((W:ℝ)+1)^2*k :=
    by exact_mod_cast h.uncounted_bound c he.cap
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr he.pos
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  linarith only [h₁,mul_le_mul_of_nonneg_left he.count
    (by positivity : 0 ≤ (Fintype.card V:ℝ)*(Fintype.card P:ℝ)^2)]

set_option maxHeartbeats 900000 in
theorem Frame.average_loss (h : Frame G χ R L W k J)
    (D : CoverList R r k m) (he : LossBounds (Fintype.card P) W k m r t b d ε)
    (X : V → Finset ℕ) (hX : ∀ x, (X x).card ≤ b) (hχ : colourCap χ d Finset.univ)
    (ha : 0 ≤ a) :
    ∑ c : P, ((G \ retained G χ X D t a c).card:ℝ) ≤
      (6*ε + 132*a)*Fintype.card V*(Fintype.card P:ℝ)^3 := by
  let v : ℝ := Fintype.card V
  let n : ℝ := Fintype.card P
  have h₁ : ∑ c : P, ((irregular G D.bad c).card:ℝ) ≤ ε*v*n^3 := by
    rw [← real_flags]
    have hl : ((flags Finset.univ (irregular G D.bad)).card:ℝ) ≤ D.bad.card*n^2 := by
      unfold n
      exact_mod_cast h.toSimple.irregular_bound D.bad
    exact hl.trans ((mul_le_mul_of_nonneg_right (D.bad_bound he.size he.overlap)
      (sq_nonneg n)).trans_eq (by unfold v n; ring))
  have h₂ : ((markedSource G χ X).card:ℝ) ≤ ε*v*n^2 := by
    have hl : ((markedSource G χ X).card:ℝ) ≤ v*((b:ℝ)*d)*n := by
      unfold v n
      exact_mod_cast h.toSimple.marked_bound hχ hX
    refine hl.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he.marks
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_)
    unfold v n
    ring
  have h₃ : ∑ c : P, ((uncounted G R t c).card:ℝ) ≤ n*(ε*v*n^2) := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun c _ => h.transport_loss he c)
  refine (Finset.sum_le_sum (fun c _ => retained_cost G χ X D t a c)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h₄ := h.toSimple.uncovered_bound D ha
  have h₂' := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (Fintype.card P:ℝ))
  unfold v n at h₁ h₂' h₃
  linarith only [h₁,h₂',h₃,h₄]

end SarnakK.SimLift
