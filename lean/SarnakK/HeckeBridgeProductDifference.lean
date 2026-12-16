module

public import SarnakK.HeckeBridgeGridInterpolation

/-!
# Differences of finite products and the separation of integer interpolation nodes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

variable {A t : ℝ} {I : Type} {s : Finset I} {f g : I → ℝ}

theorem prod_bound (h : ∀ i ∈ s, |f i| ≤ A) : |∏ i ∈ s, f i| ≤ A^s.card := by
  rw [Finset.abs_prod,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) h

theorem prod_difference (ha : 0 ≤ A) (ht : 0 ≤ t)
    (hf : ∀ i ∈ s, |f i| ≤ A) (hg : ∀ i ∈ s, |g i| ≤ A)
    (h : ∀ i ∈ s, |f i-g i| ≤ A*t) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ s.card * A^s.card * t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hm := Finset.mem_insert_self i s
    have hh {j} (hj : j ∈ s) := Finset.mem_insert_of_mem (b := i) hj
    have hv := ih (fun _ hj => hf _ (hh hj)) (fun _ hj => hg _ (hh hj))
      (fun _ hj => h _ (hh hj))
    have hw := prod_bound (s := s) (f := g) (fun _ hj => hg _ (hh hj))
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
      show ∀ x y : ℝ, f i*x-g i*y = f i*(x-y)+(f i-g i)*y by intros; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (hf i hm) hv (by positivity) ha)
      (mul_le_mul (h i hm) hw (by positivity) (by positivity))).trans_eq ?_
    push_cast
    ring

def stride (d L : ℕ) := L / (d+1)

theorem stride_pos {L : ℕ} (hl : d+1 ≤ L) : 0 < stride d L :=
  Nat.div_pos hl (Nat.succ_pos _)

theorem node_small {L : ℕ} (hi : i ≤ d) : node (stride d L) i ≤ L := by
  apply Nat.cast_le.mpr
  exact (Nat.mul_le_mul_left _ (Nat.succ_le_succ hi)).trans (Nat.div_mul_le_self L _)

theorem stride_large {L : ℕ} (hl : d+1 ≤ L) :
    (L:ℝ) ≤ 2*((d:ℝ)+1) * stride d L := by
  have hh : L ≤ 2*(d+1)*stride d L := by
    have hs := stride_pos hl
    apply (Nat.lt_mul_div_succ L (Nat.succ_pos d)).le.trans
    rw [mul_assoc]
    calc
      _ ≤ (d+1)*(2*stride d L) := Nat.mul_le_mul_left _ (by change stride d L + 1 ≤ 2*stride d L; omega)
      _ = _ := by ring
  exact_mod_cast hh

theorem node_separated (hne : i ≠ j) : (q:ℝ) ≤ |node q i - node q j| := by
  rcases lt_or_gt_of_ne hne with h|h
  · have h₁ : node q i + (q:ℝ) ≤ node q j := by
      unfold node
      exact_mod_cast (show q*(i+1)+q ≤ q*(j+1) from by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega))
    exact (by linarith : (q:ℝ) ≤ -(node q i-node q j)).trans (neg_le_abs _)
  · have h₁ : node q j + (q:ℝ) ≤ node q i := by
      unfold node
      exact_mod_cast (show q*(j+1)+q ≤ q*(i+1) from by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega))
    exact (by linarith : (q:ℝ) ≤ node q i-node q j).trans (le_abs_self _)

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
