module

public import SarnakK.PlaneKTransform
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A small mixed partial near every point of a bounded smooth function

Repeated finite differences and the real mean value theorem apply in
the prescribed order. No permutation of derivatives is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped BigOperators Classical ContDiff

variable {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ} {M R : ℝ} {n d : ℕ}

theorem axis_witness (hf : ContDiff ℝ ∞ f) (x : ι → ℝ) (i : ι) :
    ∃ y, ‖y-x‖ ≤ 1 ∧ axisDiff i f y = f (Pi.single i 1 + x) - f x := by
  let v : ι → ℝ := Pi.single i 1
  let g (t : ℝ) := f (x+t • v)
  have hd (t : ℝ) : HasDerivAt g (axisDiff i f (x+t • v)) t := by
    have h := axisDiff_line hf x v t
    rw [axisDiff_sum] at h
    exact h
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g
    (fun t => axisDiff i f (x+t • v)) zero_lt_one
    (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
    (fun t _ => hd t)
  refine ⟨x+t • v,?_,?_⟩
  · rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1.le]
    unfold v
    rw [Pi.norm_single,norm_one,mul_one]
    exact ht.2.le
  simpa only [g,one_smul,zero_smul,add_zero,sub_zero,div_one,add_comm x v] using he

theorem ordered_witness (hf : ContDiff ℝ ∞ f) (x : ι → ℝ) (n : ℕ)
    (α : Fin n → ι) (h : ∀ y, ‖y-x‖ ≤ n → |f y| ≤ M) :
    ∃ y, ‖y-x‖ ≤ n ∧ |ordered f n α y| ≤ 2^n*M := by
  induction n generalizing f M with
  | zero =>
    refine ⟨x,by simp,?_⟩
    simpa only [ordered,pow_zero,one_mul] using h x (by simp)
  | succ n ih =>
    let v : ι → ℝ := Pi.single (α 0) 1
    let g (y : ι → ℝ) := f y - f (v+y)
    have hv : ‖v‖ = 1 := by unfold v; rw [Pi.norm_single,norm_one]
    have hg : ContDiff ℝ ∞ g := hf.sub (hf.comp (contDiff_const.add contDiff_id))
    have hb (y) (hy : ‖y-x‖ ≤ n) : |g y| ≤ 2*M := by
      have hy' : ‖v+y-x‖ ≤ ↑(n+1) := by
        rw [add_sub_assoc,Nat.cast_add,Nat.cast_one]
        exact (norm_add_le _ _).trans ((add_le_add hv.le hy).trans_eq (add_comm _ _))
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (h y (by push_cast; linarith)) (h _ hy'))
    obtain ⟨z,hz,hsmall⟩ := ih hg (Fin.tail α) hb
    obtain ⟨y,hy,he⟩ := axis_witness (smooth_ordered hf n (Fin.tail α)) z (α 0)
    refine ⟨y,?_,?_⟩
    · rw [Nat.cast_add,Nat.cast_one]
      exact (norm_sub_le_norm_sub_add_norm_sub y z x).trans
        ((add_le_add hy hz).trans_eq (add_comm _ _))
    unfold g at hsmall
    rw [ordered_translate_sub hf hf] at hsmall
    rw [ordered,he,abs_sub_comm,pow_succ,mul_assoc]
    exact hsmall

end SarnakK.Flatten
