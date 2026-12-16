module

public import SarnakK.PlaneKLieDegree
public import SarnakK.PlaneKHeisGroup

/-!
# Degree and height for the Heisenberg commutator polynomial
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Heisenberg
open Malcev PrimeTransfer MvPolynomial
open scoped Classical BigOperators

variable {r D : ℕ}
open PrimeTransfer.MarkWave

variable {σ : Type} {w : σ → ℕ} {p q : MvPolynomial σ ℚ} {d a b : ℕ}

structure Simple (w : σ → ℕ) (d a : ℕ) (p : MvPolynomial σ ℚ) : Prop where
  deg : weightedTotalDegree w p ≤ d
  coeff : ScaledPoly 1 a p

theorem Simple.var (w : σ → ℕ) (i : σ) : Simple w (w i) 1 (X i) :=
  ⟨(Lie.Fits.var (D:=1) i).degree,by simpa only [Lie.Cost,pow_zero,one_pow]
    using (Lie.Cost.var (D:=1) i)⟩

theorem Simple.zero : Simple w d a (0 : MvPolynomial σ ℚ) :=
  ⟨(Lie.Fits.zero (D:=1) (n:=0)).degree,fun _ => ScaledCoeff.zero⟩

theorem Simple.neg (h : Simple w d a p) : Simple w d a (-p) := by
  refine ⟨Finset.sup_le fun l hl => ?_,fun m => ?_⟩
  · exact (le_weightedTotalDegree w (show l ∈ p.support by simpa [mem_support_iff] using hl)).trans h.deg
  obtain ⟨z,hz,ha⟩ := h.coeff m
  exact ⟨-z,by rw [coeff_neg,mul_neg,hz,Int.cast_neg],by simpa using ha⟩

theorem Simple.add (h : Simple w d a p) (h' : Simple w d b q) :
    Simple w d (a+b) (p+q) := by
  refine ⟨Finset.sup_le fun l hl => ?_,fun m => ?_⟩
  · rcases Finset.mem_union.mp (support_add hl) with hh|hh
    · exact (le_weightedTotalDegree w hh).trans h.deg
    exact (le_weightedTotalDegree w hh).trans h'.deg
  obtain ⟨z,hz,ha⟩ := h.coeff m
  obtain ⟨u,hu,hb⟩ := h'.coeff m
  change ScaledCoeff _ _ (p.coeff m + q.coeff m)
  exact ⟨z+u,by rw [mul_add,hz,hu,Int.cast_add],(Int.natAbs_add_le ..).trans (add_le_add ha hb)⟩

theorem Simple.height (h : Simple w d a p) (ha : a ≤ D) (hD : 1 ≤ D) : HeightAt D p := by
  intro m
  obtain ⟨hh,h'⟩ := (h.coeff m).size Nat.one_pos
  exact ⟨hh.trans ha,h'.trans hD⟩

theorem Simple.quad {i j : σ} (hi : w i = 1) (hj : w j = 1) :
    Simple w 2 1 (X i * X j) := by
  have hN : (X i : MvPolynomial σ ℚ).support.card ≤ 1 := by simp [support_X]
  have h := (Lie.Fits.var (w:=w) (D:=1) i).mul (Lie.Fits.var j) hN
  exact ⟨by simpa only [hi,hj] using h.degree,by simpa only [Lie.Cost,one_pow] using h.cost⟩

def mixed (a b : Fin r → σ) : MvPolynomial σ ℚ := ∑ i, X (a i) * X (b i)

theorem mixed_simple {a b : Fin r → σ} (ha : ∀ i, w (a i) = 1) (hb : ∀ i, w (b i) = 1) :
    Simple w 2 r (mixed a b) := by
  have h (i : Fin r) := Simple.quad (ha i) (hb i)
  refine ⟨Finset.sup_le fun l hl => ?_,fun m => ?_⟩
  · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (support_sum hl)
    exact (le_weightedTotalDegree w hi).trans (h i).deg
  rw [mixed,coeff_sum]
  simpa using (ScaledCoeff.sum (S:=(Finset.univ : Finset (Fin r)))
    (le_refl _) (fun i _ => (h i).coeff m))

end SarnakK.Hecke.CoordinateInverse.Heisenberg
