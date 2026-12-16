module

public import SarnakK.SignBridgeLiftTransport

/-!
# Simultaneous deletion bound for the transport counts at every radius
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

def uncounted (G : Graph V P) (R : ℕ → Point V P → Point V P → Prop)
    (t : ℕ) (c : P) : Graph V P :=
  G.filter (fun e => ¬ GoodCounts G R t c e)

theorem count_charge {t : ℕ} {c : P} {e : Arrow V P} (he : e ∈ uncounted G R t c) :
    t^2 ≤ ∑ j ∈ Finset.range 11,
      (4*(failures G R (4*j+2) e (source e c)).card * t + 8*(conflicts G R (4*j+2) c e).card) := by
  have h := (Finset.mem_filter.mp he).2
  unfold GoodCounts at h
  push Not at h
  obtain ⟨j,hj,h⟩ := h
  refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
    4*(failures G R (4*j+2) e (source e c)).card * t + 8*(conflicts G R (4*j+2) c e).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : j < 11)))
  by_cases hl : 4*(failures G R (4*j+2) e (source e c)).card ≤ t
  · exact le_trans (le_of_not_ge (fun hh => h ⟨hl,hh⟩)) (Nat.le_add_left _ _)
  rw [sq]
  exact (Nat.mul_le_mul_right t (le_of_not_ge hl)).trans (Nat.le_add_right _ _)

set_option maxHeartbeats 900000 in
theorem Frame.uncounted_bound (h : Frame G χ R L W k J) (c : P) {t : ℕ}
    (ht : t ≤ Fintype.card P) :
    (uncounted G R t c).card*t^2 ≤
      132 * Fintype.card V * Fintype.card P^3 * (W+1)^2 * k := by
  let M := Fintype.card V * ((Fintype.card P*W)*(k*Fintype.card P))
  let f (j : ℕ) (e : Arrow V P) := 4*(failures G R (4*j+2) e (source e c)).card * t +
    8*(conflicts G R (4*j+2) c e).card
  have h₁ (j : ℕ) (hj : j ∈ Finset.range 11) :
      ∑ e ∈ G, f j e ≤ 4*M*t + 8*(Fintype.card P*(M*W)) := by
    have hi : 4*j+2 < 51 := by have := Finset.mem_range.mp hj; omega
    unfold f
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum,
      ← card_flags,← card_flags]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h.triples_bound c hi)))
      (Nat.mul_le_mul_left _ (h.conflicts_bound c hi))
  have h₂ : (uncounted G R t c).card*t^2 ≤
      ∑ e ∈ uncounted G R t c, ∑ j ∈ Finset.range 11, f j e := by
    simpa only [Finset.sum_const,smul_eq_mul] using
      (Finset.sum_le_sum (s := uncounted G R t c) (f := fun _ => t^2)
        (g := fun e => ∑ j ∈ Finset.range 11, f j e) fun _ he => count_charge he)
  refine h₂.trans ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ G)).trans ?_)
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
  refine le_trans (Nat.mul_le_mul_left 11 (Nat.add_le_add_right (Nat.mul_le_mul_left (4*M) ht) _)) ?_
  unfold M
  nlinarith only [Nat.zero_le (Fintype.card V * Fintype.card P^3 * W^2 * k),
    Nat.zero_le (Fintype.card V * Fintype.card P^3 * W * k),
    Nat.zero_le (Fintype.card V * Fintype.card P^3 * k)]

end SarnakK.SimLift
