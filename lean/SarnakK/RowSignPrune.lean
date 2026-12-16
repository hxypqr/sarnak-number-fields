module

public import SarnakK.SignBridgeLiftRegion
public import SarnakK.RowSignIterate

/-!
# Discarding bad vertices while keeping the same ambient edge set
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open Overlap
variable {K : Type} [Field K] [NumberField K]
    {I P S : Finset (𝓞 K)} {G : Arcs I P} {t : ℝ}

theorem Network.card_lower (h : Network G S t) {D U : ℝ} (hD : 1 ≤ D) (hu : 0 ≤ U)
    (hs : QuotientSpread G t D U) : 1 ≤ U*S.card := by
  obtain ⟨o,ho⟩ := h.nonempty
  exact (h.reach_volume ho hD hs).1.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) hu)

omit [NumberField K] in
theorem Network.erase (h : Network G S t) (R : Finset (𝓞 K)) (hr : R ⊆ S) :
    ((inside G S).card:ℝ) ≤ ((inside G (S \ R)).card:ℝ) + 2*R.card*(P.card:ℝ)^2 := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert x R hx ih =>
    obtain ⟨hs,hR⟩ := Finset.insert_subset_iff.mp hr
    have he : S \ insert x R = (S \ R).erase x := by
      ext
      simp [and_left_comm]
    have hd : outgoing G (fun a => a.1.val) (S \ R) x ⊆ outgoing G (fun a => a.1.val) S x := by
      intro a ha
      obtain ⟨hg,he⟩ := Finset.mem_filter.mp ha
      obtain ⟨hm,h₁,h₂⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hm,(Finset.mem_sdiff.mp h₁).1,(Finset.mem_sdiff.mp h₂).1⟩,he⟩
    have hb : ((outgoing G (fun a => a.1.val) (S \ R) x).card:ℝ) ≤ (P.card:ℝ)^2 :=
      (Nat.cast_le.mpr (Finset.card_le_card hd)).trans (h.max_degree x hs)
    have hc : ((inside G (S \ R)).card:ℝ) ≤ ((inside G ((S \ R).erase x)).card:ℝ) +
        2 * (outgoing G (fun a => a.1.val) (S \ R) x).card := by
      exact_mod_cast erase_edge_cost G (fun a => a.1.val) h.symmetric (S \ R) x
    rw [he,Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    linarith only [hc,ih hR,hb]

omit [NumberField K] in
theorem Network.refineSet (h : Network G S t) {X : Finset (𝓞 K)} (hx : X ⊆ S)
    {u : ℝ} (hu : 0 < u) (hm : u*(P.card:ℝ)^2*X.card < (inside G X).card) :
    ∃ Y ⊆ X, Network G Y u := by
  let score (R : Finset (𝓞 K)) := ((inside G R).card:ℝ) - u*(P.card:ℝ)^2*R.card
  have hX : X ∈ X.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  obtain ⟨Y,hY,hmax⟩ := Finset.exists_max_image X.powerset score ⟨X,hX⟩
  have hs := Finset.mem_powerset.mp hY
  refine ⟨Y,hs,h.prime,h.injective,h.unique,h.symmetric,h.distinct,hs.trans (hx.trans h.subset),?_,hu,?_⟩
  · have hh : 0 < ((inside G Y).card:ℝ) :=
      ((sub_pos.mpr hm).trans_le (hmax X hX)).trans_le (sub_le_self _ (by positivity))
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hh)
    exact ⟨a.1.1.val,(Finset.mem_filter.mp ha).2.1⟩
  intro x hy
  have hdrop := hmax (Y.erase x)
    (Finset.mem_powerset.mpr ((Finset.erase_subset x Y).trans hs))
  have hc : (Y.card:ℝ) = ((Y.erase x).card:ℝ)+1 := by
    exact_mod_cast (Finset.card_erase_add_one hy).symm
  have he : ((inside G Y).card:ℝ) ≤ ((inside G (Y.erase x)).card:ℝ) +
      2 * (outgoing G (fun a => a.1.val) Y x).card := by
    exact_mod_cast erase_edge_cost G (fun a => a.1.val) h.symmetric Y x
  unfold score at hdrop
  rw [hc] at hdrop
  linarith only [he,hdrop]

omit [NumberField K] in
theorem Network.remove (h : Network G S t) (hp : 0 < (P.card:ℝ))
    {X : Finset (𝓞 K)} (hx : X ⊆ S)
    (hcost : 16*((S \ X).card:ℝ) ≤ t*S.card) :
    ∃ Y ⊆ X, Network G Y (t/4) := by
  have ht := h.pos
  have hs : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h.nonempty)
  refine h.refineSet hx (by positivity) ?_
  have hd := volume_degree h.degree
  change (S.card:ℝ)*(t*(P.card:ℝ)^2/2) ≤ ((inside G S).card:ℝ) at hd
  have he := h.erase (S \ X) Finset.sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hx] at he
  have h₁ := mul_le_mul_of_nonneg_right hcost (sq_nonneg (P.card:ℝ))
  have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hx))
    (show 0 ≤ t/4*(P.card:ℝ)^2 by positivity)
  linarith only [hd,he,h₁,h₂,show 0 < t*(P.card:ℝ)^2*S.card by positivity]

end SarnakK.SimLift
