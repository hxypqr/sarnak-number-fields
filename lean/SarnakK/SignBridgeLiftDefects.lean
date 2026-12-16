module

public import SarnakK.SignBridgeLiftTransport

/-!
# Averaging failures of a covering cluster over the distinguished label
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

def defects (G : Graph V P) (A : Finset (Point V P)) (a : ℝ) :=
  flags Finset.univ fun c => G.filter fun e =>
    source e c ∈ A ∧ ((successful G e A).card:ℝ) < 2*a*A.card

def slot (G : Graph V P) (A : Finset (Point V P)) (b : P × P) :=
  A.filter fun x => ∃ y, ((x.1,b.1),(y,b.2)) ∈ G

theorem Simple.defects_bound (h : Simple G) (A : Finset (Point V P)) {a : ℝ}
    (ha : 0 ≤ a) :
    ((defects G A a).card:ℝ) ≤ (Fintype.card P:ℝ)^2 * (2*a*A.card) := by
  let F (b : P × P) := if ((slot G A b).card:ℝ) < 2*a*A.card then slot G A b else ∅
  have hf : ∀ b ∈ (Finset.univ : Finset (P × P)), ((F b).card:ℝ) ≤ 2*a*A.card := by
    intro b _
    unfold F
    split
    · exact le_of_lt (by assumption)
    rw [Finset.card_empty,Nat.cast_zero]
    positivity
  have hb := real_flags_le hf
  rw [Finset.card_univ,Fintype.card_prod,Nat.cast_mul,← sq] at hb
  let q (ce : P × Arrow V P) := ((ce.2.1.2,ce.2.2.2),source ce.2 ce.1)
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn q ?_ ?_)) hb
  · rintro ⟨c,e⟩ h₀
    obtain ⟨he,hx,hs⟩ := Finset.mem_filter.mp (mem_flags.mp h₀).2
    have hslot : slot G A (e.1.2,e.2.2) = successful G e A := by
      ext x; simp only [slot,successful,accepts,Finset.mem_filter]
    refine mem_flags.mpr ⟨Finset.mem_univ _,?_⟩
    change source e c ∈ F (e.1.2,e.2.2)
    rw [show F (e.1.2,e.2.2) = successful G e A by
      unfold F; rw [hslot,ite_eq_left hs]]
    exact Finset.mem_filter.mpr ⟨hx,accepts.start he c⟩
  · rintro ⟨c,e⟩ h₀ ⟨d,f⟩ h₁ he
    simp only [q,source,Prod.mk.injEq] at he
    exact Prod.ext he.2.2 (h.edge_eq (Finset.mem_filter.mp (mem_flags.mp h₀).2).1
      (Finset.mem_filter.mp (mem_flags.mp h₁).2).1 he.2.1 he.1.1 he.1.2)

def uncovered (G : Graph V P) {r m : ℕ} (D : CoverList R r k m) (a : ℝ) (c : P) :=
  G.filter fun e => ¬ Covered G D a c e

set_option maxHeartbeats 800000 in
theorem Simple.uncovered_bound (h : Simple G) {r m : ℕ} (D : CoverList R r k m)
    {a : ℝ} (ha : 0 ≤ a) :
    ∑ c : P, ((uncovered G D a c).card:ℝ) ≤
      66*a*Fintype.card V*(Fintype.card P:ℝ)^3 := by
  let F (i : ℕ) := (D.sets i).biUnion fun A => defects G A a
  have hf (i) (hi : i ∈ Finset.range 11) :
      ((F i).card:ℝ) ≤ (Fintype.card P:ℝ)^2 * (2*a) * (3*Fintype.card (Point V P)) := by
    have hi' : i ≤ 12 := by have := Finset.mem_range.mp hi; omega
    obtain ⟨_,hc⟩ := D.valid i hi'
    refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum (fun A _ => h.defects_bound A ha)).trans ?_
    simp only [← mul_assoc,← Finset.mul_sum]
    have hs : (∑ A ∈ D.sets i, (A.card:ℝ)) ≤ 3*Fintype.card (Point V P) := by
      exact_mod_cast hc.size
    rw [mul_assoc _ (3:ℝ) (Fintype.card (Point V P):ℝ)]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hu : flags Finset.univ (uncovered G D a) ⊆ (Finset.range 11).biUnion F := by
    rintro ⟨c,e⟩ h₀
    obtain ⟨he,hn⟩ := Finset.mem_filter.mp (mem_flags.mp h₀).2
    unfold Covered at hn
    push Not at hn
    obtain ⟨i,hi,A,hA,hx,hs⟩ := hn
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),Finset.mem_biUnion.mpr
      ⟨A,hA,mem_flags.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨he,hx,hs⟩⟩⟩⟩
  rw [← real_flags]
  refine (Nat.cast_le.mpr ((Finset.card_le_card hu).trans Finset.card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum hf).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold Point
  rw [Fintype.card_prod,Nat.cast_mul]
  push_cast
  ring

end SarnakK.SimLift
