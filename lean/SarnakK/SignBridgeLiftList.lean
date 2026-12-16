module

public import SarnakK.SignBridgeLiftCounts

/-!
# A common family of covers and exceptional labelled points for all choices of mark
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

def steps (R : ℕ → Point V P → Point V P → Prop) (i : ℕ) := R (4*i)

structure CoverList (R : ℕ → Point V P → Point V P → Prop) (r k m : ℕ) where
  sets : ℕ → Finset (Finset (Point V P))
  bad : Finset (Point V P)
  valid : ∀ j ≤ 12, ∃ B, LocalCover (R (4*j)) (R (4*j+2)) (R (4*j+3)) r k m (sets j) B
  terminal : LocalCover (R 48) (R 50) (R 51) r k m (sets 12) bad

variable {r m : ℕ}

theorem Frame.covers (h : Frame G χ R L W k J) (hr : k ≤ r)
    (hgap : 2*(Fintype.card P*W)*k ≤ r^2)
    (hm : 2*(Fintype.card P*W)^2 ≤ m*r^2) (ht : 2*(m*k) ≤ r) :
    Nonempty (CoverList R r k m) := by
  have aux (j : ℕ) (hj : j ≤ 12) : ∃ C bad,
      LocalCover (R (4*j)) (R (4*j+2)) (R (4*j+3)) r k m C bad :=
    local_cover h.pos hr hgap hm ht (h.common (4*j) (by omega)) (h.common (4*j+1) (by omega))
      (h.common (4*j+2) (by omega)) (h.two (by omega))
  choose! C B hC using aux
  exact ⟨⟨C,B 12,fun j hj => ⟨B j,hC j hj⟩,hC 12 le_rfl⟩⟩

theorem CoverList.cover (D : CoverList R r k m) {j : ℕ} (hj : j ≤ 12)
    {S : Finset (Point V P)} (hs : Clique (steps R j) S) (hr : (r:ℝ) ≤ S.card)
    {x : Point V P} (hx : x ∈ S) :
    ∃ A ∈ D.sets j, x ∈ A ∧ S.card ≤ A.card ∧ Clique (R (4*j+2)) A := by
  obtain ⟨_,hc⟩ := D.valid j hj
  obtain ⟨T,hT,hx',h⟩ := hc.covers _ hs (Nat.cast_le.mp hr) _ hx
  exact ⟨T,hT,hx',h,hc.enlarged _ hT⟩

theorem union_spec {α U : Type} [Fintype α] {z : U → α} {Q : ℕ → α → α → Prop}
    {x : U} {s : ℕ} {t : ℝ} {a : α} (ha : a ∈ regularUnion z Q s t x) :
    ∃ i ≤ s, ∃ S, cluster z Q x i S ∧ t ≤ (S.card:ℝ) ∧ a ∈ S :=
  (Finset.mem_filter.mp ha).2

set_option maxHeartbeats 900000 in
theorem Frame.regular (h : Frame G χ R L W k J) (D : CoverList R r k m)
    {U : Type} {z : U → Point V P} {x : U} (hx : z x ∉ D.bad) :
    Clique (R 51) (regularUnion z (steps R) 12 r x) := by
  intro a ha b hb
  obtain ⟨i,hi,A,hA,hr,ha⟩ := union_spec ha
  obtain ⟨j,hj,B,hB,hs,hb⟩ := union_spec hb
  have h₁ : Clique (R 48) A := fun x hx y hy =>
    h.mono (4*i) 48 (by omega) (by decide) x y (hA.2 x hx y hy)
  have h₂ : Clique (R 48) B := fun x hx y hy =>
    h.mono (4*j) 48 (by omega) (by decide) x y (hB.2 x hx y hy)
  exact D.terminal.regular _ hx A B h₁ (Nat.cast_le.mp hr) h₂
    (Nat.cast_le.mp hs) hA.1 hB.1 a ha b hb

end SarnakK.SimLift
