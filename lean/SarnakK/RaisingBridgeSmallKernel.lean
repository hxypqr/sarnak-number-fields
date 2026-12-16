module

public import SarnakK.RaisingBridgeChain

/-!
# A bounded integral null vector for a singular integer system

Eliminate one active column at a time without division. The number of
rows is arbitrary. The exponent depends only on the number of columns.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.SmallKernel
open scoped Classical

variable {ι κ : Type} {D n : ℕ} {S : Finset ι}


def exponent : ℕ → ℕ
  | 0 => 1
  | m+1 => 2 + 3 * exponent m

theorem exponent_pos (n : ℕ) : 0 < exponent n := by
  cases n <;> simp only [exponent] <;> omega

def eliminate (A : κ → ι → ℤ) (t : κ) (c : ι) (j : κ) (i : ι) :=
  A t c*A j i - A j c*A t i

theorem elimination_size {A : κ → ι → ℤ} (h : ∀ j i, (A j i).natAbs ≤ D)
    (hd : 2 ≤ D) (t : κ) (c : ι) (j : κ) (i : ι) :
    (eliminate A t c j i).natAbs ≤ D^3 := by
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact (Nat.add_le_add (Nat.mul_le_mul (h _ _) (h _ _))
    (Nat.mul_le_mul (h _ _) (h _ _))).trans
      ((by ring : D*D+D*D = 2*(D*D)).trans_le
        ((Nat.mul_le_mul_right _ hd).trans_eq (by ring)))

theorem elimination_eq {A : κ → ι → ℤ} {x : ι → ℝ}
    (hx : ∀ j, ∑ i ∈ S, (A j i:ℝ)*x i = 0) (t : κ) (c : ι) (j : κ) :
    ∑ i ∈ S.erase c, (eliminate A t c j i:ℝ)*x i = 0 := by
  have he : ∑ i ∈ S, (eliminate A t c j i:ℝ)*x i =
      A t c * (∑ i ∈ S, (A j i:ℝ)*x i) - A j c * (∑ i ∈ S, (A t i:ℝ)*x i) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [eliminate,Int.cast_sub,Int.cast_mul,Int.cast_mul]
    ring
  rw [← show (∑ i ∈ S, (eliminate A t c j i:ℝ)*x i) = 0 by rw [he,hx,hx,mul_zero,mul_zero,sub_zero]]
  apply Finset.sum_subset (Finset.erase_subset _ _)
  intro i hi hne
  have hi' : i = c := by by_contra hn; exact hne (Finset.mem_erase.mpr ⟨hn,hi⟩)
  rw [hi',eliminate,mul_comm (A t c),sub_self,Int.cast_zero,zero_mul]

theorem elimination_active {A : κ → ι → ℤ} {x : ι → ℝ} {t : κ} {c : ι}
    (hx : ∀ j, ∑ i ∈ S, (A j i:ℝ)*x i = 0) (hn : ∃ i ∈ S, x i ≠ 0)
    (hc : c ∈ S) (hp : A t c ≠ 0) : ∃ i ∈ S.erase c, x i ≠ 0 := by
  by_contra! h
  obtain ⟨i,hi,hn⟩ := hn
  have he : i = c := by
    by_contra hne
    exact hn (h _ (Finset.mem_erase.mpr ⟨hne,hi⟩))
  subst i
  have hz := hx t
  rw [Finset.sum_eq_single_of_mem c hc (fun i hi hi' =>
    by rw [h i (Finset.mem_erase.mpr ⟨hi',hi⟩),mul_zero])] at hz
  exact (mul_ne_zero (Int.cast_ne_zero.mpr hp) hn) hz

def restore (A : κ → ι → ℤ) (t : κ) (c : ι) (S : Finset ι) (z : ι → ℤ) (i : ι) :=
  if i = c then -(∑ k ∈ S.erase c, A t k*z k) else A t c*z i

theorem restore_eq {A : κ → ι → ℤ} {t : κ} {c : ι} {z : ι → ℤ}
    (hc : c ∈ S) (hz : ∀ j, ∑ i ∈ S.erase c, eliminate A t c j i*z i = 0) (j : κ) :
    ∑ i ∈ S, A j i*restore A t c S z i = 0 := by
  rw [← Finset.add_sum_erase _ _ hc,restore,ite_eq_left rfl,mul_neg,Finset.mul_sum,
    ← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl ?_).trans (hz j)
  intro i hi
  rw [restore,ite_eq_right (Finset.mem_erase.mp hi).1,eliminate]
  ring

theorem restore_size {A : κ → ι → ℤ} {z : ι → ℤ} (t : κ) (c : ι)
    (ha : ∀ j i, (A j i).natAbs ≤ D) (hs : S.card ≤ D) (hd : 2 ≤ D)
    (hz : ∀ i, (z i).natAbs ≤ (D^3)^exponent n) (i : ι) :
    (restore A t c S z i).natAbs ≤ D^exponent (n+1) := by
  rw [exponent,pow_add,pow_two,pow_mul,restore]
  split
  · rw [Int.natAbs_neg]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ S.erase c, D*(D^3)^exponent n := Finset.sum_le_sum fun j _ => by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (ha _ _) (hz _)
      _ ≤ _ := by
        rw [Finset.sum_const,smul_eq_mul,← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Finset.card_erase_le.trans hs))
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul ((ha _ _).trans (Nat.le_mul_of_pos_right _ (by omega))) (hz _)

theorem exists_on (A : κ → ι → ℤ) (x : ι → ℝ) (hd : 2 ≤ D)
    (hS : S.card ≤ D) (hn : S.card ≤ n) (ha : ∀ j i, (A j i).natAbs ≤ D)
    (hx : ∀ j, ∑ i ∈ S, (A j i:ℝ)*x i = 0) (hxx : ∃ i ∈ S, x i ≠ 0) :
    ∃ z : ι → ℤ, (∀ i, (z i).natAbs ≤ D^exponent n) ∧ (∃ i ∈ S, z i ≠ 0) ∧
      ∀ j, ∑ i ∈ S, A j i*z i = 0 := by
  induction n generalizing D S A with
  | zero =>
    obtain ⟨i,hi,_⟩ := hxx
    exact (Nat.not_lt_of_ge hn (Finset.card_pos.mpr ⟨i,hi⟩)).elim
  | succ n ih =>
    by_cases h : ∃ t, ∃ c ∈ S, A t c ≠ 0
    · obtain ⟨t,c,hc,hp⟩ := h
      have hle : D ≤ D^3 := Nat.le_self_pow (by decide) _
      have hlt := Finset.card_erase_lt_of_mem hc
      obtain ⟨z,hz,⟨i,hi,hi'⟩,he⟩ := ih (eliminate A t c) (hd.trans hle)
        (hlt.le.trans (hS.trans hle)) (by omega) (elimination_size ha hd t c)
        (elimination_eq hx t c) (elimination_active hx hxx hc hp)
      obtain ⟨hi₁,hi₂⟩ := Finset.mem_erase.mp hi
      exact ⟨restore A t c S z,restore_size t c ha hS hd hz,
        ⟨i,hi₂,by rw [restore,ite_eq_right hi₁]; exact mul_ne_zero hp hi'⟩,restore_eq hc he⟩
    push Not at h
    obtain ⟨i,hi,_⟩ := hxx
    refine ⟨fun _ => 1,fun _ => ?_,⟨i,hi,one_ne_zero⟩,?_⟩
    · rw [Int.natAbs_one]; exact one_le_pow₀ (by omega)
    exact fun j => Finset.sum_eq_zero fun l hl => by rw [h j _ hl,zero_mul]

end SarnakK.PrimeTransfer.SmallKernel
