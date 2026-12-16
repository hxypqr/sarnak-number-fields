module

public import SarnakK.SignBridgeLoss

/-!
# Eliminating all repeated labels in a mixed cube
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

variable {G ι : Type} [AddCommGroup G] [Fintype G] [Fintype ι] [Nonempty ι]
variable {μ : ι → Law G} {δ : ℝ} {f : G → ℂ}

theorem aggregate (μ : ι → Law G) (n : ℕ) (L : List (Law G)) {ε : ℝ}
    (hi : ∀ R, (block μ n R f)^(2^cost n) ≤
      mixed (List.replicate (rank n) (uniform G) ++ R) f + ε) :
    (branch μ n L f)^(2^cost n) ≤
      block μ n (List.replicate (rank n) (uniform G) ++ uniform G :: L) f + ε := by
  unfold branch
  refine (Law.power _ _ _).trans ?_
  conv_rhs => unfold block
  rw [← Law.add_const]
  refine Law.mono _ fun j => (hi _).trans_eq (congrArg (· + ε) ?_)
  rw [← List.append_assoc,← List.append_assoc]
  exact mixed_perm (List.perm_append_comm.append_right _) _

theorem merge_base (n : ℕ) (L : List (Law G)) :
    List.replicate (rank n) (uniform G) ++
        (List.replicate (rank n) (uniform G) ++ uniform G :: L) =
      List.replicate (rank (n+1)) (uniform G) ++ L := by
  rw [rank_succ,List.replicate_add,List.replicate_add]
  simp only [List.replicate_one,List.append_assoc,List.singleton_append]

theorem PairMix.concatenate (hm : PairMix μ δ) (hδ : 0 ≤ δ) (hf : UnitTest f)
    (n : ℕ) (L : List (Law G)) :
    (block μ n L f)^(2^cost n) ≤
      mixed (List.replicate (rank n) (uniform G) ++ L) f + loss n * toll ι δ := by
  induction n generalizing L with
  | zero => simp [cost,rank,block,loss,Law.const]
  | succ n ih =>
    let R := List.replicate (rank n) (uniform G) ++ uniform G :: L
    let x := (block μ (n+1) L f)^(2^(2*n+1))
    have ht : 0 ≤ toll ι δ := by unfold toll; positivity
    obtain ⟨hx,hx'⟩ : 0 ≤ x ∧ x ≤ 1 := by
      obtain ⟨hz,ho⟩ := block_unit μ n L hf
      exact ⟨pow_nonneg hz _,pow_le_one₀ hz ho⟩
    have ha : x^(2^cost n) ≤ block μ n R f + (2^cost n + loss n) * toll ι δ := by
      have h₁ := power_error (cost n) hx hx' ht (hm.iterate hδ hf n L)
      have h₂ := aggregate μ n L ih
      refine h₁.trans ((add_le_add_left h₂ _).trans_eq ?_)
      dsimp only [R]
      ring
    have hC := loss_nonneg n
    have hb := power_error (cost n) (pow_nonneg hx _) (pow_le_one₀ hx hx') (by positivity) ha
    have hc := ih R
    dsimp only [R] at hc
    rw [merge_base] at hc
    rw [cost,pow_add (2:ℕ) (2*n+1+cost n),pow_mul,pow_add (2:ℕ) (2*n+1),pow_mul]
    refine hb.trans ((add_le_add_left hc _).trans_eq ?_)
    rw [loss]
    ring

end SarnakK.DifferenceLaw
