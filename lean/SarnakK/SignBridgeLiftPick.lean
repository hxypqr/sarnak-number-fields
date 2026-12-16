module

public import SarnakK.SignBridgeLiftSelect
public import SarnakK.SignBridgeLiftLoss

/-!
# Choosing a single mark with regular seeds and both deletion budgets
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

variable {m r t b d : ℕ} {ε σ u v η μ ρ Z : ℝ}

def regularSeeds (D : CoverList R r k m) (s : ℝ) (U : Finset V) (c : P) :=
  (seeds R s U c).filter (fun x => (x,c) ∉ D.bad)

theorem seed_loss (D : CoverList R r k m) (s : ℝ) (U : Finset V) :
    (∑ c : P, ((seeds R s U c).card:ℝ)) ≤
      (∑ c : P, ((regularSeeds D s U c).card:ℝ)) + D.bad.card := by
  rw [← real_flags,← real_flags]
  have h : flags Finset.univ (seeds R s U) ⊆
      flags Finset.univ (regularSeeds D s U) ∪ D.bad.image Prod.swap := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_flags.mp hy
    by_cases hb : (y.2,y.1) ∈ D.bad
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_,hb,rfl⟩))
    exact Finset.mem_union.mpr (Or.inl (mem_flags.mpr
      ⟨h₁,Finset.mem_filter.mpr ⟨h₂,hb⟩⟩))
  have h' := (Finset.card_le_card h).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  exact_mod_cast h'

set_option maxHeartbeats 1200000 in
theorem Frame.select (h : Frame G χ R L W k J) (D : CoverList R r k m)
    (he : LossBounds (Fintype.card P) W k m r t b d ε) (hε : 0 ≤ ε)
    (X : V → Finset ℕ) (hX : ∀ x, (X x).card ≤ b) (hc : colourCap χ d Finset.univ)
    {U : Finset V} (hj : 0 < J) (hp : 0 < (Fintype.card P:ℝ))
    (ht : 0 ≤ ρ) (h₁ : ρ/2*Z ≤ U.card) (h₂ : (Fintype.card V:ℝ) ≤ Z)
    (hs : 0 ≤ σ) (hsmall : W*J*σ ≤ ρ^3/32)
    (hd : (d:ℝ) ≤ ρ^3/32*Fintype.card P)
    (hg : ∀ x ∈ U, ρ/2*(Fintype.card P:ℝ)^2 ≤ (fan G x).card)
    (hZ : 0 < Z) (hu : 0 ≤ u) (hv : 0 ≤ v) (hη : 0 < η) (hμ : 0 < μ)
    (hgap : σ + (6*ε+132*u)/η + (6*ε+132*v)/μ < ρ^3/16-ε) :
    ∃ c, σ*Z ≤ (regularSeeds D (σ*Fintype.card P) U c).card ∧
      ((G \ retained G χ X D t u c).card:ℝ) ≤ η*Z*(Fintype.card P:ℝ)^2 ∧
      ((G \ retained G χ X D t v c).card:ℝ) ≤ μ*Z*(Fintype.card P:ℝ)^2 := by
  have hff := h.seed_average hj hc hp ht h₁ h₂ hs hsmall hd hg
  have hbad : (D.bad.card:ℝ) ≤ ε*Z*Fintype.card P :=
    (D.bad_bound he.size he.overlap).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hε) hp.le)
  refine three_tests hZ hp hη hμ rfl hs hgap
    (fun c => (regularSeeds D (σ*Fintype.card P) U c).card)
    (fun c => (G \ retained G χ X D t u c).card)
    (fun c => (G \ retained G χ X D t v c).card) ?_ (fun _ => by positivity)
    (fun _ => by positivity) ?_ ?_ ?_
  · exact fun c => (Nat.cast_le.mpr (Finset.card_le_univ _)).trans h₂
  · linarith only [hff,hbad,seed_loss D (σ*Fintype.card P) U]
  · exact (h.average_loss D he X hX hc hu).trans (by gcongr)
  exact (h.average_loss D he X hX hc hv).trans (by gcongr)

end SarnakK.SimLift
