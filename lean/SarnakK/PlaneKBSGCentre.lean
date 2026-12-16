module

public import SarnakK.PlaneKBSGCommon

/-!
# Removing endpoints with too many weakly connected partners
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.BSG
open Finset
open scoped Classical BigOperators _root_.Pointwise

variable {G : Type} [AddCommGroup G] {δ N : ℝ} {A X S B : Finset G}

variable {q : ℝ}

def keep (A X S : Finset G) (q : ℝ) :=
  S.filter fun x => 4*((badRow A X S q x).card:ℝ) ≤ S.card

def middle (A X S : Finset G) (q : ℝ) (x y : G) :=
  S \ (badRow A X S q x ∪ badRow A X S q y)

omit [AddCommGroup G] in
theorem card_sdiff_le (B S : Finset G) :
    (S.card:ℝ) ≤ ((S \ B).card:ℝ) + B.card := by
  have h := Finset.card_sdiff_add_card_inter S B
  have h' : (S ∩ B).card ≤ B.card := card_le_card inter_subset_right
  exact_mod_cast (show S.card ≤ (S \ B).card + B.card by omega)

theorem keep_size (hs : 0 < (S.card:ℝ)) (h : 16*bad A X S q ≤ (S.card:ℝ)^2) :
    (S.card:ℝ)/2 ≤ (keep A X S q).card := by
  let T := keep A X S q
  have hm : ((S \ T).card:ℝ) * S.card ≤ 4*bad A X S q := by
    rw [← nsmul_eq_mul,← sum_const,bad,Finset.mul_sum]
    refine (sum_le_sum (s:=S \ T) (g:=fun x => 4*((badRow A X S q x).card:ℝ))
      (fun x hx => ?_)).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun _ _ _ => by positivity))
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact le_of_not_ge fun hn => hx' (mem_filter.mpr ⟨hx,hn⟩)
  have hd : ((S \ T).card:ℝ) ≤ S.card/2 := by
    apply le_of_mul_le_mul_right _ hs
    nlinarith
  change (S.card:ℝ)/2 ≤ (T.card:ℝ)
  linarith [card_sdiff_le T S]

theorem middle_size {x y : G} (hx : x ∈ keep A X S q) (hy : y ∈ keep A X S q) :
    (S.card:ℝ)/2 ≤ (middle A X S q x y).card := by
  let U := badRow A X S q x
  let V := badRow A X S q y
  have h : ((U ∪ V).card:ℝ) ≤ (U.card:ℝ) + V.card := by
    exact_mod_cast card_union_le U V
  have hx' : 4*(U.card:ℝ) ≤ S.card := (mem_filter.mp hx).2
  have hy' : 4*(V.card:ℝ) ≤ S.card := (mem_filter.mp hy).2
  change (S.card:ℝ)/2 ≤ ((S \ (U ∪ V)).card:ℝ)
  linarith [card_sdiff_le (U ∪ V) S]

theorem middle_common {x y z : G} (hz : z ∈ middle A X S q x y) :
    q ≤ ((common A X x z).card:ℝ) ∧ q ≤ ((common A X y z).card:ℝ) := by
  obtain ⟨hz,hh⟩ := mem_sdiff.mp hz
  exact ⟨le_of_not_gt fun h => hh (mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)),
    le_of_not_gt fun h => hh (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))⟩

end SarnakK.Hecke.CoordinateInverse.BSG
