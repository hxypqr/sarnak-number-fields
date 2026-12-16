module

public import SarnakK.PlaneKBSGCentre

/-!
# Encoding four-edge paths by four popular sums
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.BSG
open Finset
open scoped Classical BigOperators _root_.Pointwise

variable {G : Type} [AddCommGroup G] {δ N : ℝ} {A X S B : Finset G}

variable {q : ℝ} {x y : G}

def paths (A X S : Finset G) (q : ℝ) (x y : G) :=
  (middle A X S q x y).sigma fun z => common A X x z ×ˢ common A X y z

def label (x y : G) (t : Σ _ : G, G × G) :=
  ((t.2.1+x,t.2.1+t.1),(t.2.2+t.1,t.2.2+y))

def value (w : (G × G) × (G × G)) := w.1.1 - w.1.2 + w.2.1 - w.2.2

def tuples (X : Finset G) := (X ×ˢ X) ×ˢ (X ×ˢ X)

def level (X : Finset G) (z : G) := (tuples X).filter fun w => value w = z

theorem label_injective (x y : G) : Function.Injective (label x y) := by
  rintro ⟨z,a,b⟩ ⟨z',a',b'⟩ h
  simp only [label,Prod.mk.injEq,add_left_inj] at h
  obtain ⟨⟨rfl,hz⟩,_,rfl⟩ := h
  rw [add_left_cancel hz]

theorem path_le : (paths A X S q x y).card ≤ (level X (x-y)).card := by
  apply card_le_card_of_injOn (label x y) _ (label_injective x y).injOn
  rintro ⟨z,a,b⟩ ht
  obtain ⟨_,h⟩ := mem_sigma.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp h
  obtain ⟨_,ha₁,ha₂⟩ := mem_filter.mp ha
  obtain ⟨_,hb₁,hb₂⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha₁,ha₂⟩,
    mem_product.mpr ⟨hb₂,hb₁⟩⟩,?_⟩
  simp only [value,label]
  abel

theorem level_size (hq : 0 ≤ q) (hx : x ∈ keep A X S q) (hy : y ∈ keep A X S q) :
    (S.card:ℝ)/2*q^2 ≤ ((level X (x-y)).card:ℝ) := by
  refine le_trans ?_ (Nat.cast_le.mpr (path_le (A:=A) (S:=S) (q:=q)))
  refine (mul_le_mul_of_nonneg_right (middle_size hx hy) (sq_nonneg q)).trans ?_
  rw [paths,card_sigma,Nat.cast_sum,← nsmul_eq_mul,← Finset.sum_const]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨hx',hy'⟩ := middle_common hz
  rw [card_product,Nat.cast_mul,sq]
  exact mul_le_mul hx' hy' hq (Nat.cast_nonneg _)

theorem diff_count (hq : 0 ≤ q) (hB : B ⊆ keep A X S q) :
    ((B-B).card:ℝ) * ((S.card:ℝ)/2 * q^2) ≤ (X.card:ℝ)^4 := by
  have h₀ : ∑ z ∈ B-B, (level X z).card ≤ (tuples X).card := by
    unfold level
    rw [sum_card_fiberwise_eq_card_filter (tuples X) (B-B) value]
    exact card_filter_le _ _
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (g:=fun z => ((level X z).card:ℝ)) (fun z hz => ?_)).trans ?_
  · obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    exact level_size hq (hB hx) (hB hy)
  rw [← Nat.cast_sum]
  refine (Nat.cast_le.mpr h₀).trans_eq ?_
  simp only [tuples,card_product,Nat.cast_mul]
  ring

end SarnakK.Hecke.CoordinateInverse.BSG
