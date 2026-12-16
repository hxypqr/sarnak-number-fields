module

public import Mathlib.NumberTheory.Bernoulli

public import SarnakK.HeckeBridgeCoefficientGrid

/-!
# Discrete integration of bounded-degree natural sequences
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace PowerGrid
open Malcev Polynomial
variable {d j k l s : ℕ} {f g : ℕ → ℝ}

open Interpolation

def HasDegree (d : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ n : ℕ, f n = p.eval (n:ℝ)

namespace HasDegree

theorem mono (hf : HasDegree d f) (hd : d ≤ k) : HasDegree k f := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p,hp.trans hd,he⟩

theorem constant (x : ℝ) (d : ℕ) : HasDegree d (fun _ => x) :=
  ⟨C x,by simp,fun _ => by simp⟩

theorem add (hf : HasDegree d f) (hg : HasDegree d g) :
    HasDegree d (fun n => f n + g n) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,he'⟩ := hg
  exact ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),fun n => by rw [eval_add,← he,← he']⟩

theorem mul (hf : HasDegree d f) (hg : HasDegree j g) :
    HasDegree (d+j) (fun n => f n * g n) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,he'⟩ := hg
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun n => by rw [eval_mul,← he,← he']⟩

theorem scale (hf : HasDegree d f) (x : ℝ) : HasDegree d (fun n => x * f n) := by
  simpa only [zero_add] using (constant x 0).mul hf

theorem sub (hf : HasDegree d f) (hg : HasDegree d g) :
    HasDegree d (fun n => f n - g n) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using hf.add (hg.scale (-1))

theorem power (hf : HasDegree d f) (k : ℕ) : HasDegree (k*d) (fun n => (f n)^k) := by
  induction k with
  | zero => simpa only [zero_mul,pow_zero] using constant 1 0
  | succ k h => simpa only [Nat.succ_mul,pow_succ] using h.mul hf

theorem sums {I : Type} (u : Finset I) {x : I → ℕ → ℝ}
    (h : ∀ i ∈ u, HasDegree d (x i)) : HasDegree d (fun n => ∑ i ∈ u, x i n) := by
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using constant 0 d
  | @insert i v hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (Finset.mem_insert_self ..)).add
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem products {I : Type} (u : Finset I) {x : I → ℕ → ℝ} {w : I → ℕ}
    (h : ∀ i ∈ u, HasDegree (w i) (x i)) :
    HasDegree (∑ i ∈ u, w i) (fun n => ∏ i ∈ u, x i n) := by
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.prod_empty] using constant 1 0
  | @insert i v hi ih =>
    simpa only [Finset.sum_insert hi,Finset.prod_insert hi] using (h i (Finset.mem_insert_self ..)).mul
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem sum_powers (d : ℕ) : HasDegree (d+1) (fun n => ∑ k ∈ Finset.range n, (k:ℝ)^d) := by
  let c (i : ℕ) := (_root_.bernoulli i:ℝ) * (d+1).choose i / (d+1:ℕ)
  refine ⟨∑ i ∈ Finset.range (d+1), monomial (d+1-i) (c i),
    natDegree_sum_le_of_forall_le _ _ (fun _ _ => (natDegree_monomial_le _).trans (Nat.sub_le _ _)),?_⟩
  intro n
  have h := congrArg (Rat.cast (K := ℝ)) (sum_range_pow n d)
  push_cast at h
  dsimp only
  rw [h,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [eval_monomial,c]
  push_cast
  ring

theorem integrate (hf : HasDegree d f) :
    HasDegree (d+1) (fun n => ∑ i ∈ Finset.range n, f i) := by
  obtain ⟨p,hp,he⟩ := hf
  simp only [he,eval_range hp]
  conv =>
    arg 2
    ext n
    rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  apply sums
  intro i hi
  exact ((sum_powers i).scale (p.coeff i)).mono (Nat.succ_le_succ (Nat.le_of_lt_succ
    (Finset.mem_range.mp hi)))

theorem step (h : HasDegree d (fun n => f (n+1) - f n)) : HasDegree (d+1) f := by
  have h' := h.integrate.add (constant (f 0) (d+1))
  simpa only [Finset.sum_range_sub,sub_add_cancel] using h'

end HasDegree
end PowerGrid
end Lifting
end SarnakK.PrimeTransfer.MarkWave
