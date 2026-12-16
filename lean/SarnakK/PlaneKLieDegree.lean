module

public import SarnakK.PlaneKLieHeight

/-!
# Graded arithmetic with a common denominator
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open Malcev PrimeTransfer PrimeTransfer.MarkWave MvPolynomial
open scoped Classical BigOperators

variable {σ : Type} {r s M D a b n : ℕ}
open scoped _root_.Pointwise

structure Fits (D : ℕ) (w : σ → ℕ) (a n : ℕ) (p : MvPolynomial σ ℚ) : Prop where
  degree : weightedTotalDegree w p ≤ a
  cost : Cost D n p

namespace Fits
variable {p q : MvPolynomial σ ℚ} {w : σ → ℕ} {m : ℕ}

theorem zero : Fits D w a n 0 :=
  ⟨by rw [weightedTotalDegree_zero]; exact Nat.zero_le _,Cost.zero⟩

theorem var (i : σ) : Fits D w (w i) 0 (X i) := by
  refine ⟨Finset.sup_le fun l hl => ?_,Cost.var i⟩
  rw [support_X,Finset.mem_singleton] at hl
  rw [hl]
  rw [Finsupp.weight_single,one_smul]

theorem constant {c : ℚ} (hc : c.den ∣ D) (hn : c.num.natAbs ≤ D) :
    Fits D w 0 1 (C c) := by
  refine ⟨Finset.sup_le fun l hl => ?_,Cost.constant hc hn⟩
  rw [support_C] at hl
  split at hl
  · exact (Finset.notMem_empty _ hl).elim
  rw [Finset.mem_singleton] at hl
  rw [hl,map_zero]

theorem mono (h : Fits D w a n p) (hd : 1 ≤ D) (ha : a ≤ b) (hn : n ≤ m) :
    Fits D w b m p :=
  ⟨h.degree.trans ha,h.cost.mono hd hn⟩

theorem neg (h : Fits D w a n p) : Fits D w a n (-p) := by
  refine ⟨Finset.sup_le fun l hl => ?_,h.cost.neg⟩
  exact (le_weightedTotalDegree w (show l ∈ p.support by simpa [mem_support_iff] using hl)).trans h.degree

theorem add (h : Fits D w a n p) (h' : Fits D w a n q) (hd : 2 ≤ D) :
    Fits D w a (n+1) (p+q) := by
  refine ⟨Finset.sup_le fun l hl => ?_,h.cost.add h'.cost hd⟩
  rcases Finset.mem_union.mp (support_add hl) with h₀|h₀
  · exact (le_weightedTotalDegree w h₀).trans h.degree
  exact (le_weightedTotalDegree w h₀).trans h'.degree

theorem sub (h : Fits D w a n p) (h' : Fits D w a n q) (hd : 2 ≤ D) :
    Fits D w a (n+1) (p-q) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg hd

theorem sum {ι : Type} {S : Finset ι} {f : ι → MvPolynomial σ ℚ}
    (hs : S.card ≤ D) (hf : ∀ i ∈ S, Fits D w a n (f i)) :
    Fits D w a (n+1) (∑ i ∈ S, f i) := by
  refine ⟨Finset.sup_le fun l hl => ?_,Cost.sum hs (fun i hi => (hf i hi).cost)⟩
  obtain ⟨i,hi,h₀⟩ := Finset.mem_biUnion.mp (support_sum hl)
  exact (le_weightedTotalDegree w h₀).trans (hf i hi).degree

theorem mul (h : Fits D w a n p) (h' : Fits D w b m q) (hp : p.support.card ≤ D) :
    Fits D w (a+b) (n+m+1) (p*q) := by
  refine ⟨Finset.sup_le fun l hl => ?_,h.cost.mul h'.cost hp⟩
  obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hl)
  rw [map_add]
  exact add_le_add ((le_weightedTotalDegree w hi).trans h.degree)
    ((le_weightedTotalDegree w hj).trans h'.degree)

theorem card [Fintype σ] (h : Fits D w a n p) (hw : ∀ i, 0 < w i)
    (ha : a ≤ s) (hd : (s+1)^Fintype.card σ ≤ D) : p.support.card ≤ D :=
  (polynomial_card ((ordinary_le_weighted hw _).trans (h.degree.trans ha))).trans hd

end Fits
end SarnakK.Hecke.CoordinateInverse.Lie
