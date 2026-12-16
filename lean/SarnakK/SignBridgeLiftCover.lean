module

public import SarnakK.SignBridgeLiftPacking

/-!
# Regularity at one radius from two-step local occupancy
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet

variable {α : Type} [Fintype α] {r k m n : ℕ} {R R₁ R₂ R₃ : α → α → Prop}

def Clique (R : α → α → Prop) (T : Finset α) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, R x y

structure LocalCover (R R₂ R₃ : α → α → Prop) (r k m : ℕ)
    (C : Finset (Finset α)) (bad : Finset α) : Prop where
  size : (∑ S ∈ C, S.card) ≤ 3*Fintype.card α
  small : bad.card*r ≤ 2*Fintype.card α*(m*k)
  enlarged : ∀ S ∈ C, Clique R₂ S
  covers : ∀ S, Clique R S → r ≤ S.card → ∀ x ∈ S, ∃ T ∈ C, x ∈ T ∧ S.card ≤ T.card
  regular : ∀ x ∉ bad, ∀ A B, Clique R A → r ≤ A.card → Clique R B → r ≤ B.card →
    x ∈ A → x ∈ B → ∀ a ∈ A, ∀ b ∈ B, R₃ a b

def twoStep (R : α → α → Prop) (x : α) : Finset α :=
  Finset.univ.filter fun y => ∃ z, R x z ∧ R z y

set_option maxHeartbeats 1100000 in
theorem local_cover (hk : 0 < k) (hr : k ≤ r) (hgap : 2*n*k ≤ r^2)
    (hm : 2*n^2 ≤ m*r^2) (ht : 2*(m*k) ≤ r)
    (h₁ : commonRule k R R₁) (h₂ : commonRule k R₁ R₂) (h₃ : commonRule k R₂ R₃)
    (hn : ∀ x, (twoStep R₂ x).card ≤ n) :
    ∃ C bad, LocalCover R R₂ R₃ r k m C bad := by
  let F := Finset.univ.filter (fun S : Finset α => Clique R S ∧ r ≤ S.card)
  have hF (S) (hs : S ∈ F) : Clique R S := (Finset.mem_filter.mp hs).2.1
  have hs (S) (h : S ∈ F) : r ≤ S.card := (Finset.mem_filter.mp h).2.2
  have hs' S h := hr.trans (hs S h)
  obtain ⟨G,hp,C,hC,hcov,hsize⟩ := cluster_cover Finset.univ F k hk
    (fun _ _ => Finset.subset_univ _) hs'
  let E := envelope F k
  have hE T (hT : T ∈ G) : Clique R₂ (E T) :=
    envelope_related hF h₁ h₂ (hp.subset hT) (hs' T (hp.subset hT))
  have hsub T hT : T ⊆ E T := (hC T hT).1.trans (hC T hT).2
  have hr' := hk.trans_le hr
  have hnear : ∀ T ∈ G, (nearby G E T).card ≤ m := by
    intro T hT
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (hr'.trans_le (hs _ (hp.subset hT)))
    have hnG : nearby G E T ⊆ G := Finset.filter_subset _ _
    have hu : ∀ U ∈ nearby G E T, U ⊆ twoStep R₂ x := by
      intro U hU y hy
      obtain ⟨hu,z,hz⟩ := Finset.mem_filter.mp hU
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,
        hE T hT x (hsub T hT hx) z ha,hE U hu z hb y (hsub U hu hy)⟩
    apply le_of_mul_le_mul_right _ (pow_pos hr' 2)
    exact (packing_multiplicity _ _ (hn x) hu
      (fun U hU => hs _ (hp.subset (hnG hU)))
      (fun U hU V hV => hp.sparse _ (hnG hU) _ (hnG hV)) hgap).trans hm
  have hcost := cost_near hnear hsub hp.sparse
  have hp' := packing_count Finset.univ (fun _ _ => Finset.subset_univ _)
    (fun T hT => hs T (hp.subset hT)) hcost ht
  rw [Finset.card_univ] at hp' hsize
  refine ⟨G.image C,thinOverlap G E k,?_,?_,?_,?_,?_⟩
  · refine (Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans ?_
    exact hsize.trans (by linarith only [hp'.2])
  · refine (Nat.mul_le_mul_right r (thin_near hnear)).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ hp'.1
  · intro S hS
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
    exact fun x hx y hy => hE T hT x ((hC T hT).2 hx) y ((hC T hT).2 hy)
  · intro S hcl hsz x hx
    obtain ⟨T,hT,hx',hsz'⟩ := hcov S (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hcl,hsz⟩) x hx
    exact ⟨C T,Finset.mem_image_of_mem C hT,hx',hsz'⟩
  intro x hx A B ha ha' hb hb' hxa hxb
  exact regular_through hp hs' hF h₁ h₂ h₃ hx
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,ha'⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,hb'⟩) hxa hxb

end SarnakK.SimLift
