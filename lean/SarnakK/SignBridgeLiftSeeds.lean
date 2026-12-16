module

public import SarnakK.SignBridgeLiftCold

/-!
# Large middle clusters account for a positive fraction of walks
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

variable {u : ℝ} {U : Finset V}

set_option maxHeartbeats 480000 in
theorem Frame.cold_bound (h : Frame G χ R L W k J) (hj : 0 < J) (hu : 0 ≤ u)
    (U : Finset V) :
    ((cold G χ R u U).card:ℝ) ≤ (Fintype.card V:ℝ)*Fintype.card P*
      (Fintype.card P*W*J:ℝ)*u := by
  have aux (a b : Point V P) : ∃ f : Point V P → Fin J, χ a.2 ≠ χ b.2 →
      ∀ x y, joinsPoint G a x → joinsPoint G b x → joinsPoint G a y → joinsPoint G b y →
        f x = f y → R 0 x y := by
    by_cases hn : χ a.2 ≠ χ b.2
    · obtain ⟨f,hf⟩ := h.classes a b hn
      exact ⟨f,fun _ => hf⟩
    exact ⟨fun _ => ⟨0,hj⟩,fun h => (hn h).elim⟩
  choose f hf using aux
  let B := flags Finset.univ fun a => neighbours L a ×ˢ (Finset.univ : Finset (Fin J))
  have hB : B.card ≤ Fintype.card V*Fintype.card P*(Fintype.card P*W*J) := by
    rw [← Fintype.card_prod,← Finset.card_univ]
    refine card_flags_le ?_
    intro a _
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (h.near a)
  let name := (fun w : Arrow V P × Arrow V P => (w.1.2,w.2.2,f w.1.2 w.2.2 w.1.1))
  have hkey : ∀ w ∈ cold G χ R u U, name w ∈ B := by
    rintro ⟨e,g⟩ he
    exact mem_flags.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h.endpoints (Finset.mem_filter.mp he).1⟩,Finset.mem_univ _⟩⟩
  refine (fibre_count (cold G χ R u U) B name hkey (r := u) ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hu)
  intro j _
  convert h.cold_fibre (U := U) f hf hu j using 1
  congr 3

theorem Simple.warm_bound (h : Simple G) (χ : P → ℕ) (R : ℕ → Point V P → Point V P → Prop)
    (u : ℝ) (U : Finset V) :
    ((walks G χ U).card:ℝ) ≤ (cold G χ R u U).card +
      (∑ c : P, ((seeds R u U c).card:ℝ))*(Fintype.card P:ℝ)^2 := by
  let A := flags Finset.univ (seeds R u U)
  let Y := walks G χ U \ cold G χ R u U
  let f (w : Arrow V P × Arrow V P) := (w.1.1.swap,w.1.2.2,w.2.2.2)
  have hY : Y.card ≤ (A ×ˢ (Finset.univ : Finset (P × P))).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · rintro ⟨e,g⟩ hw
      obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hw
      have hh : large R u e.1 :=
        Classical.byContradiction fun hn => h₂ (Finset.mem_filter.mpr ⟨h₁,hn⟩)
      exact Finset.mem_product.mpr ⟨mem_flags.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨(walks_spec h₁).2.2.2.1,hh⟩⟩,Finset.mem_univ _⟩
    rintro ⟨e,g⟩ h₁ ⟨e',g'⟩ h₂ h₃
    obtain ⟨he,hg,heq,_,_⟩ := walks_spec (Finset.mem_sdiff.mp h₁).1
    obtain ⟨he',hg',heq',_,_⟩ := walks_spec (Finset.mem_sdiff.mp h₂).1
    simp only [f,Prod.mk.injEq] at h₃
    have hv : e.1 = e'.1 := Prod.swap_injective h₃.1
    have hv' := heq.symm.trans (hv.trans heq')
    exact Prod.ext (h.switch.edge_eq he he' (congrArg Prod.fst hv) (congrArg Prod.snd hv) h₃.2.1)
      (h.switch.edge_eq hg hg' (congrArg Prod.fst hv') (congrArg Prod.snd hv') h₃.2.2)
  have hs : walks G χ U ⊆ cold G χ R u U ∪ Y := fun w hw =>
    Finset.mem_union.mpr (or_iff_not_imp_left.mpr fun hn => Finset.mem_sdiff.mpr ⟨hw,hn⟩)
  have hc := (Finset.card_le_card hs).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hY _))
  rw [Finset.card_product,Finset.card_univ,Fintype.card_prod,← sq] at hc
  rw [← real_flags]
  exact_mod_cast hc

end SarnakK.SimLift
