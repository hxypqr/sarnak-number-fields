module

public import SarnakK.SignBridgeMixing

/-!
# Freezing independent directions during a label replacement
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

variable {G ι : Type} [AddCommGroup G] [Fintype G] [Fintype ι] [Nonempty ι]

theorem Law.add_const {α : Type} (θ : Law α) (F : α → ℝ) (x : ℝ) :
    θ.avg (fun i => F i + x) = θ.avg F + x := by
  simp only [Law.avg,Finset.expect_add_distrib,Fintype.expect_const]

theorem mixed_middle (M : List (Law G)) (ν : Law G) (L : List (Law G)) (f : G → ℂ) :
    mixed (M ++ ν :: L) f = (diff ν).avg fun h => mixed (M ++ L) (vdiff f h) := by
  rw [mixed_perm List.perm_append_comm,List.cons_append,mixed_cons]
  exact Law.congr _ fun h => mixed_perm List.perm_append_comm _

theorem block_cons (μ : ι → Law G) (n : ℕ) (ν : Law G) (L : List (Law G)) (f : G → ℂ) :
    block μ n (ν :: L) f = (diff ν).avg fun h => block μ n L (vdiff f h) := by
  simp only [block,mixed_middle]
  rw [Law.swap]

theorem branch_cons (μ : ι → Law G) (n : ℕ) (ν : Law G) (L : List (Law G)) (f : G → ℂ) :
    branch μ n (ν :: L) f = (diff ν).avg fun h => branch μ n L (vdiff f h) := by
  let M (i j : ι) := List.replicate n (μ i) ++ List.replicate n (μ j) ++ [uniform G]
  have hb (R : List (Law G)) (g : G → ℂ) :
      branch μ n R g = (uniform ι).avg fun j => (uniform ι).avg fun i =>
        mixed (M i j ++ R) g := by
    simp only [branch,block,M,List.append_assoc,List.singleton_append]
  simp only [hb,mixed_middle]
  rw [Law.swap (diff ν)]
  exact Law.congr _ fun j => Law.swap _ _ _

theorem PairMix.iterate {μ : ι → Law G} {δ : ℝ} {f : G → ℂ}
    (hm : PairMix μ δ) (hδ : 0 ≤ δ) (hf : UnitTest f) (n : ℕ) (L : List (Law G)) :
    (block μ (n+1) L f)^(2^(2*n+1)) ≤ branch μ n L f + toll ι δ := by
  induction L generalizing f with
  | nil => exact hm.initial hδ hf n
  | cons ν L ih =>
    rw [block_cons,branch_cons,← Law.add_const]
    exact (Law.power _ _ _).trans (Law.mono _ fun h => ih (hf.vdiff h))

end SarnakK.DifferenceLaw
