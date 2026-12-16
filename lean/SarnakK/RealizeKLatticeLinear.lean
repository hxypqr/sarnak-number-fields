module

public import SarnakK.RealizeKLatticeBasis
public import SarnakK.RealizeKLatticeChart

/-!
# Local additivity along a short lattice expansion

An integer combination whose total length stays inside the domain
may be evaluated generator by generator. A large generator with zero
coefficient does not need to be in the local domain.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
open scoped Classical BigOperators

variable {r : ℕ} {A : Type} [AddCommGroup A] {Λ : AddSubgroup (V r)}
  {σ : ℝ} {f : V r → A} {x : V r}

def Local (f : V r → A) (Λ : AddSubgroup (V r)) (σ : ℝ) : Prop :=
  ∀ x ∈ Λ, ∀ y ∈ Λ, ‖x‖ ≤ σ → ‖y‖ ≤ σ → ‖x+y‖ ≤ σ → f (x+y) = f x + f y

theorem Local.zero (h : Local f Λ σ) (hs : 0 ≤ σ) : f 0 = 0 := by
  have hn : ‖(0:V r)‖ ≤ σ := by simpa using hs
  have he := h _ Λ.zero_mem _ Λ.zero_mem hn hn (by simpa using hs)
  rw [zero_add] at he
  exact add_left_cancel (show f 0 + f 0 = f 0 + 0 from he.symm.trans (add_zero _).symm)

theorem Local.nsmul (h : Local f Λ σ) (hx : x ∈ Λ) (n : ℕ) (hn : ‖n • x‖ ≤ σ) :
    f (n • x) = n • f x := by
  induction n with
  | zero =>
    rw [zero_smul,zero_smul,h.zero (by simpa using hn)]
  | succ n ih =>
    have he : ‖(n+1) • x‖ = ‖n • x‖ + ‖x‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ n,
        norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),Nat.cast_succ]
      ring
    have hp : ‖n • x‖ ≤ σ := by linarith [norm_nonneg x]
    have hx' : ‖x‖ ≤ σ := by linarith [norm_nonneg (n • x)]
    rw [succ_nsmul,succ_nsmul,h _ (Λ.nsmul_mem hx n) _ hx hp hx'
      (by rwa [← succ_nsmul]),ih hp]

theorem Local.zsmul (h : Local f Λ σ) (hx : x ∈ Λ) (m : ℤ) (hm : ‖m • x‖ ≤ σ) :
    f (m • x) = m • f x := by
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast,natCast_zsmul] at hm ⊢
    exact h.nsmul hx n hm
  | negSucc n =>
    rw [Int.negSucc_eq,← Nat.cast_succ,neg_smul,natCast_zsmul,norm_neg] at hm
    rw [Int.negSucc_eq,← Nat.cast_succ,neg_smul,natCast_zsmul,neg_smul,natCast_zsmul,
      ← h.nsmul hx _ hm]
    have hs := (norm_nonneg _).trans hm
    have ha := Λ.nsmul_mem hx (n+1)
    rw [eq_neg_iff_add_eq_zero,← h _ (Λ.neg_mem ha) _ ha (by rwa [norm_neg]) hm
      (by simpa using hs),neg_add_cancel,h.zero hs]

theorem part_le_total {I : Type} (s : Finset I) (v : I → V r) {i : I} (hi : i ∈ s) :
    ‖v i‖ ≤ ∑ j ∈ s, ‖v j‖ :=
  Finset.single_le_sum (fun _ _ => norm_nonneg _) hi

theorem Local.sum {I : Type} (h : Local f Λ σ) (s : Finset I) (v : I → V r)
    (hv : ∀ i, v i ∈ Λ) (hs : ∑ i ∈ s, ‖v i‖ ≤ σ) :
    f (∑ i ∈ s, v i) = ∑ i ∈ s, f (v i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,h.zero (by simpa using hs)]
  | @insert i s hi ih =>
    have ha := (norm_sum_le _ v).trans hs
    rw [Finset.sum_insert hi] at ha hs
    have ht : ∑ j ∈ s, ‖v j‖ ≤ σ := (le_add_of_nonneg_left (norm_nonneg _)).trans hs
    rw [Finset.sum_insert hi,Finset.sum_insert hi,h _ (hv i) _ (Λ.sum_mem fun _ _ => hv _)
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans hs)
      ((norm_sum_le _ _).trans ht) ha,ih ht]

theorem Local.expansion {I : Type} [Fintype I] (h : Local f Λ σ)
    {v : I → V r} (hv : ∀ i, v i ∈ Λ) {m : I → ℤ}
    (hs : ∑ i, ‖m i • v i‖ ≤ σ) :
    f (∑ i, m i • v i) = ∑ i, m i • f (v i) := by
  rw [h.sum _ _ (fun i => Λ.zsmul_mem (hv i) _) hs]
  exact Finset.sum_congr rfl fun i hi => h.zsmul (hv i) _
    ((part_le_total _ _ hi).trans hs)

end SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
