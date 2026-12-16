module

public import SarnakK.SignBridgeGraphGap
public import SarnakK.RaisingBridgeSpacing

/-!
# A widely separated subfamily retains a fixed fraction of any total weight
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem spaced_weight (e : Coordinates K) {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ D : ℕ, 0 < D ∧
    ∀ {ι : Type} [Fintype ι] {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)}
      {L X B : ℝ} {H k : ℕ}, 0 < H → CutWindows e x I L X H B c k →
      ∀ w : ι → ℝ, ∃ U : Finset ι,
      (∑ i, w i) ≤ D * ∑ i ∈ U, w i ∧
      ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∃ φ : K →+* ℂ,
        ((m*H:ℕ):ℝ) ≤ ‖φ (x i : K)-φ (x j : K)‖ := by
  obtain ⟨A,hA,h⟩ := embedding_inverse e
  obtain ⟨n,hn⟩ := exists_nat_gt ((A*m + c)/c)
  have hn' : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hn)
  let _ : NeZero n := ⟨hn'.ne'⟩
  let C := Fin dK → ZMod n
  refine ⟨Fintype.card C,Fintype.card_pos,?_⟩
  intro ι inst x I L X B H k hH W w
  let f (i : ι) : C := fun l => (⌊(e (x i) l:ℝ)/(c*H)⌋ : ZMod n)
  obtain ⟨t,ht⟩ := heavy_fibre Finset.univ f w
  refine ⟨_,ht,?_⟩
  intro i hi j hj hne
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
  have hc' := hi.trans hj.symm
  obtain ⟨l,hl⟩ := W.apart i j hne
  rw [map_sub,Pi.sub_apply,Int.cast_sub] at hl
  have hgap := floor_gap (by positivity) hl (congrFun hc' l)
  by_contra! Hsmall
  have hs := h (m*H:ℕ) (by positivity) (x i) (x j) (fun φ => (Hsmall φ).le) l
  rw [map_sub,Pi.sub_apply,Int.cast_sub,Nat.cast_mul] at hs
  have hH' : 0 < (H:ℝ) := by positivity
  linarith only [hgap,hs,mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hn) hH']

end SarnakK.PrimeTransfer.MarkGraph
