module

public import Mathlib

/-!
# Popular sums from a lower bound on additive energy
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.BSG
open Finset
open scoped Classical BigOperators _root_.Pointwise

variable {G : Type} [AddCommGroup G] {δ N : ℝ} {A X S B : Finset G}

def fibre (A : Finset G) (z : G) := (A ×ˢ A).filter fun t => t.1+t.2 = z

def rep (A : Finset G) (z : G) := ((fibre A z).card : ℝ)

def nbr (A X : Finset G) (x : G) := A.filter fun y => x+y ∈ X

theorem rep_nonneg (A : Finset G) (z : G) : 0 ≤ rep A z := Nat.cast_nonneg _

theorem rep_le (A : Finset G) (z : G) : rep A z ≤ A.card := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ ht => (mem_product.mp (mem_filter.mp ht).1).1
  intro a ha b hb he
  obtain ⟨_,ha'⟩ := mem_filter.mp ha
  obtain ⟨_,hb'⟩ := mem_filter.mp hb
  rw [he] at ha'
  exact Prod.ext he (add_left_cancel (ha'.trans hb'.symm))

theorem sum_rep (A X : Finset G) :
    ∑ z ∈ X, rep A z = ((A ×ˢ A).filter (fun t => t.1+t.2 ∈ X)).card := by
  unfold rep fibre
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter (A ×ˢ A) X (fun t : G × G => t.1+t.2)]

theorem sum_rep_nbr (A X : Finset G) :
    ∑ z ∈ X, rep A z = ∑ x ∈ A, ((nbr A X x).card:ℝ) := by
  rw [sum_rep,← Finset.sum_boole,Finset.sum_product]
  exact sum_congr rfl fun _ _ => by rw [Finset.sum_boole]; rfl

theorem sum_rep_all (A : Finset G) : ∑ z ∈ A+A, rep A z = (A.card:ℝ)^2 := by
  rw [sum_rep,filter_eq_self.mpr (fun _ ht => add_mem_add
    (mem_product.mp ht).1 (mem_product.mp ht).2),card_product,Nat.cast_mul,sq]

theorem sum_rep_energy (A : Finset G) :
    ∑ z ∈ A+A, rep A z ^ 2 = (A.addEnergy A:ℝ) := by
  rw [Finset.addEnergy_eq_sum_sq']
  simp only [Nat.cast_sum,Nat.cast_pow,rep,fibre]

def popular (A : Finset G) (q : ℝ) := (A+A).filter fun z => q ≤ rep A z

theorem popular_size (hA : (A.card:ℝ) ≤ N) (hN : 0 < N) (hd : 0 < δ) :
    ((popular A (δ*N/2)).card:ℝ) ≤ 2*N/δ := by
  have h : ((popular A (δ*N/2)).card:ℝ)*(δ*N/2) ≤ N^2 := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine (sum_le_sum (fun _ hz => (mem_filter.mp hz).2)).trans ?_
    rw [sum_rep]
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [card_product,Nat.cast_mul,← sq]
    exact pow_le_pow_left₀ (by positivity) hA _
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_right _ hN
  linarith

theorem popular_edges (hA : (A.card:ℝ) ≤ N) (hN : 0 < N) (hd : 0 < δ)
    (he : δ*N^3 ≤ (A.addEnergy A:ℝ)) :
    δ*N^2/2 ≤ ∑ x ∈ A, ((nbr A (popular A (δ*N/2)) x).card:ℝ) := by
  let q := δ*N/2
  have hterm (z : G) : rep A z ^ 2 ≤ q * rep A z +
      (if q ≤ rep A z then N * rep A z else 0) := by
    have hn := rep_nonneg A z
    split
    · exact (show rep A z ^ 2 ≤ N*rep A z by
        rw [sq]; exact mul_le_mul_of_nonneg_right ((rep_le A z).trans hA) hn).trans
        (le_add_of_nonneg_left (mul_nonneg (by unfold q; positivity) hn))
    next hz =>
      rw [add_zero,sq]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hz) hn
  have h := sum_le_sum (s:=A+A) (fun z _ => hterm z)
  rw [sum_rep_energy,sum_add_distrib,← Finset.mul_sum,sum_rep_all,
    ← sum_filter,← Finset.mul_sum,sum_rep_nbr] at h
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hA 2)
    (show 0 ≤ q by unfold q; positivity)
  apply le_of_mul_le_mul_left _ hN
  unfold popular
  unfold q at h hh
  linarith

end SarnakK.Hecke.CoordinateInverse.BSG
