module

public import SarnakK.SignBridgeDuplicate

/-!
# Replacing a family of equal labels by two smaller families

Off the diagonal, only the distribution of the difference of the
two last steps matters. The diagonal costs one divided by the
number of labels. All other independent directions can be frozen
before starting the replacement.
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

variable {G ι : Type} [AddCommGroup G] [Fintype G] [Fintype ι] [Nonempty ι]

def PairMix (μ : ι → Law G) (δ : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ F : G → ℝ, (∀ x, |F x| ≤ 1) →
    (diff (μ i)).avg (fun u => (diff (μ j)).avg fun v => F (u-v)) ≤
      (uniform G).avg F + δ

def toll (ι : Type) [Fintype ι] (δ : ℝ) := δ + 1 / Fintype.card ι

def block (μ : ι → Law G) (n : ℕ) (L : List (Law G)) (f : G → ℂ) : ℝ :=
  (uniform ι).avg fun i => mixed (List.replicate n (μ i) ++ L) f

def branch (μ : ι → Law G) (n : ℕ) (L : List (Law G)) (f : G → ℂ) : ℝ :=
  (uniform ι).avg fun j => block μ n (List.replicate n (μ j) ++ uniform G :: L) f

variable {μ : ι → Law G} {δ : ℝ} {f : G → ℂ}

set_option maxHeartbeats 800000 in
theorem PairMix.average (hm : PairMix μ δ) (hδ : 0 ≤ δ) (hf : UnitTest f)
    (L : ι → ι → List (Law G)) :
    ((uniform ι).avg fun i => (uniform ι).avg fun j =>
      (diff (μ i)).avg fun u => (diff (μ j)).avg fun v =>
        mixed (L i j) (vdiff f (u-v))) ≤
    ((uniform ι).avg fun i => (uniform ι).avg fun j =>
      mixed (uniform G :: L i j) f) + toll ι δ := by
  classical
  have hs (i : ι) : (𝔼 j, if i = j then (1:ℝ) else 0) = 1 / Fintype.card ι := by
    rw [Fintype.expect_eq_sum_div_card]; simp
  have hc (i j : ι) :
      ((diff (μ i)).avg fun u => (diff (μ j)).avg fun v =>
        mixed (L i j) (vdiff f (u-v))) ≤
      mixed (uniform G :: L i j) f + δ + if i = j then 1 else 0 := by
    split
    next _ =>
      refine le_trans ?_ (le_add_of_nonneg_left
        (add_nonneg (mixed_nonneg _ _ f hf) hδ))
      refine (Law.mono _ (g := fun _ => (1:ℝ)) fun u => ?_).trans_eq (Law.const _ _)
      exact (Law.mono _ (g := fun _ => (1:ℝ)) fun v =>
        (le_abs_self _).trans (mixed_bound _ (hf.vdiff _))).trans_eq (Law.const _ _)
    next h =>
      rw [add_zero,mixed_cons,diff_uniform]
      exact hm i j h (fun t => mixed (L i j) (vdiff f t)) fun t => mixed_bound _ (hf.vdiff t)
  refine (Law.mono (uniform ι) fun i => Law.mono (uniform ι) fun j => hc i j).trans_eq ?_
  simp only [uniform_avg,Finset.expect_add_distrib,hs,Fintype.expect_const,toll,add_assoc]

theorem PairMix.initial (hm : PairMix μ δ) (hδ : 0 ≤ δ) (hf : UnitTest f) (n : ℕ) :
    (block μ (n+1) [] f)^(2^(2*n+1)) ≤ branch μ n [] f + toll ι δ := by
  let L i := List.replicate n (μ i)
  have he : block μ (n+1) [] f = diagonal (uniform ι) μ (n+1) f := by
    simp only [block,diagonal,List.append_nil]
  rw [he]
  refine (replacement (uniform ι) μ n hf).trans
    ((hm.average hδ hf (fun i j => L i ++ L j)).trans_eq ?_)
  apply congrArg (· + toll ι δ)
  rw [Law.swap]
  refine Law.congr _ fun j => Law.congr _ fun i => ?_
  change mixed (uniform G :: (L i ++ L j)) f = mixed (L i ++ (L j ++ [uniform G])) f
  rw [← List.append_assoc]
  exact mixed_perm (List.perm_append_comm (l₁ := [uniform G]) (l₂ := L i ++ L j)) _

end SarnakK.DifferenceLaw
