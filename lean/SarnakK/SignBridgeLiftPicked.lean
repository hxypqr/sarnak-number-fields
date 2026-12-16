module

public import SarnakK.SignBridgeLiftMembers
public import SarnakK.SignBridgeLiftToll

/-!
# Mark-free matching in the selected unions
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

structure Picked (G H : Graph V P) (χ : P → ℕ) (X : V → Finset ℕ)
    (R : Point V P → Point V P → Prop) (c : P) (S : V → Finset (Point V P)) : Prop where
  sub : H ⊆ G
  member : ∀ x, ∀ i ∈ S x, χ i.2 ≠ χ c ∧ χ i.2 ∉ X x ∧ R (x,c) i
  cluster : ∀ x, Clique R (S x)
  transport : ∀ e ∈ H, χ e.1.2 ∉ X e.1.1 ∧
    ∃ i ∈ S e.1.1, ∃ j ∈ S e.2.1, matching G e i j

variable {b d : ℕ} {σ t₀ t β C ε δ : ℝ} {c : P} {X : V → Finset ℕ}

set_option maxHeartbeats 950000 in
theorem Frame.picked (h : Frame G χ R L W k J)
    (F : Fee (Fintype.card P) W k J b d σ t₀ t β C ε δ)
    (D : CoverList R F.r k F.m) (hc : colourCap χ d Finset.univ)
    (hX : ∀ x, (X x).card ≤ b)
    (hs : H ⊆ retained G χ X D F.j F.v c)
    (ht : ∀ e ∈ H, stored (cluster (markPoint c) (steps R)) 10
      (σ*Fintype.card P*F.u^4*F.v^6) e.1.1) :
    Picked G H χ X (R 51) c (cleanSet D χ X c) := by
  refine ⟨Finset.Subset.trans hs retained_sub,fun _ _ ha => h.clean_member ha,
    fun _ => h.clean_clique D,?_⟩
  intro e he
  obtain ⟨h₁,h₂,h₃,ha,hb⟩ := retained_mem (hs he)
  have h₄ : target e c ∉ D.bad := (retained_mem
    (h.toSimple.retained.symmetric _ _ (hs he))).2.1
  have hr := h.transport h₁ F.pair F.vpos F.small ha hb
    (z := markPoint c) (x := e.1.1) (y := e.2.1) rfl rfl
  have hu : 0 ≤ σ*Fintype.card P*F.u^4*F.v^6 := by
    have := F.seeds
    positivity
  have hq : (F.r:ℝ) ≤ σ*Fintype.card P*F.u^4*F.v^6*F.v := by
    rw [mul_assoc (σ*Fintype.card P*F.u^4),← pow_succ]
    exact F.store
  have hB (x) : (insert (χ c) (X x)).card * (d*W) ≤ (b+1)*(d*W) :=
    Nat.mul_le_mul_right _ ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hX x) 1))
  have hn := F.marked
  rw [two_mul] at hn
  obtain ⟨a,ha,b,hb,hx,hy,hm⟩ := regular_edge hu F.vpos F.vle hq le_rfl (ht _ he) hr
    (fun a => χ a.2) (insert (χ c) (X e.1.1)) (insert (χ c) (X e.2.1))
    (h.union_cap hc _ _ _) (h.union_cap hc _ _ _)
    (Nat.cast_lt.mpr (lt_of_le_of_lt (Nat.add_le_add (hB _) (hB _)) hn))
  exact ⟨h₃,a,Finset.mem_filter.mpr ⟨ha,h₂,hx⟩,b,Finset.mem_filter.mpr ⟨hb,h₄,hy⟩,hm⟩

end SarnakK.SimLift
