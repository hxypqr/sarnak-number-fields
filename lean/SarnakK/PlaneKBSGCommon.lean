module

public import SarnakK.PlaneKBSGPopular

/-!
# A large neighbourhood with few poorly connected pairs

The second moment of the degree supplies one neighbourhood in which
most pairs have many common neighbours in the ambient graph.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.BSG
open Finset
open scoped Classical BigOperators _root_.Pointwise

variable {G : Type} [AddCommGroup G] {δ N : ℝ} {A X S B : Finset G}

def common (A X : Finset G) (u v : G) :=
  A.filter fun a => a+u ∈ X ∧ a+v ∈ X

def badRow (A X S : Finset G) (q : ℝ) (u : G) :=
  S.filter fun v => ((common A X u v).card:ℝ) < q

def bad (A X S : Finset G) (q : ℝ) := ∑ u ∈ S, ((badRow A X S q u).card:ℝ)

theorem bad_nonneg (A X S : Finset G) (q : ℝ) : 0 ≤ bad A X S q :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem bad_double (A X : Finset G) (q : ℝ) (a : G) :
    bad A X (nbr A X a) q =
    ∑ t ∈ A ×ˢ A,
      if a+t.1 ∈ X ∧ a+t.2 ∈ X ∧ ((common A X t.1 t.2).card:ℝ) < q then (1:ℝ) else 0 := by
  rw [bad,nbr,sum_filter,sum_product]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : a+u ∈ X
  · simp only [hu,true_and,ite_true,badRow,filter_filter,Finset.sum_boole]
  simp [hu]

theorem bad_sum {q : ℝ} (hq : 0 ≤ q) (A X : Finset G) :
    ∑ a ∈ A, bad A X (nbr A X a) q ≤ (A.card:ℝ)^2 * q := by
  simp_rw [bad_double]
  rw [sum_comm,sq,← Nat.cast_mul,← card_product,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : ((common A X t.1 t.2).card:ℝ) < q
  · simp only [ht,and_true,Finset.sum_boole]
    exact ht.le
  simpa only [ht,and_false,ite_false,sum_const_zero] using hq

theorem second_moment (hA : (A.card:ℝ) ≤ N) (hN : 0 < N) (hd : 0 < δ)
    (he : δ*N^2/2 ≤ ∑ x ∈ A, ((nbr A X x).card:ℝ)) :
    δ^2*N^3/4 ≤ ∑ x ∈ A, ((nbr A X x).card:ℝ)^2 := by
  let d (x : G) := ((nbr A X x).card:ℝ)
  have h : (∑ x ∈ A, d x)^2 ≤ (A.card:ℝ) * ∑ x ∈ A, d x ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (R:=ℝ) A 1 d
  have h' := (pow_le_pow_left₀ (by positivity) he 2).trans (h.trans
    (mul_le_mul_of_nonneg_right hA (sum_nonneg fun _ _ => sq_nonneg _)))
  apply le_of_mul_le_mul_left _ hN
  exact (show N*(δ^2*N^3/4) = (δ*N^2/2)^2 by ring).le.trans h'

theorem neighbourhood (hA : (A.card:ℝ) ≤ N) (hN : 0 < N) (hd : 0 < δ)
    (he : δ*N^2/2 ≤ ∑ x ∈ A, ((nbr A X x).card:ℝ)) :
    ∃ S ⊆ A, δ*N/4 ≤ (S.card:ℝ) ∧
      16*bad A X S (δ^2*N/128) ≤ (S.card:ℝ)^2 := by
  let q := δ^2*N/128
  have hb := (bad_sum (show 0 ≤ q by unfold q; positivity) A X).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA 2)
      (by unfold q; positivity))
  have hm := second_moment hA hN hd he
  obtain ⟨a,_,ha'⟩ : ∃ a ∈ A, (δ*N/4)^2 + 16*bad A X (nbr A X a) q ≤
      ((nbr A X a).card:ℝ)^2 := by
    by_contra! h
    have hu := sum_le_sum fun a ha => (h a ha).le
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum] at hu
    have hv := mul_le_mul_of_nonneg_right hA (sq_nonneg (δ*N/4))
    unfold q at hb hu
    linarith [show 0 < δ^2*N^3 by positivity]
  refine ⟨nbr A X a,filter_subset ..,?_,(le_add_of_nonneg_left (sq_nonneg _)).trans ha'⟩
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    ((le_add_of_nonneg_right (mul_nonneg (by norm_num) (bad_nonneg ..))).trans ha')

end SarnakK.Hecke.CoordinateInverse.BSG
