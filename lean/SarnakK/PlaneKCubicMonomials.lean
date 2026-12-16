module

public import SarnakK.PlaneKCubicCoords
public import SarnakK.PlaneKHeisQuadratic

/-!
# Height estimates for the monomials in cubic jet multiplication
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Cubic
open Malcev PrimeTransfer Heisenberg
open scoped Classical BigOperators

variable {r D : ℕ}

open MvPolynomial PrimeTransfer.MarkWave
variable {σ : Type} {w : σ → ℕ} {d a b : ℕ} {p : MvPolynomial σ ℚ}

theorem raise (h : Simple w d a p) (hab : a ≤ b) : Simple w d b p := by
  refine ⟨h.deg,fun m => ?_⟩
  obtain ⟨z,hz,ha⟩ := h.coeff m
  exact ⟨z,hz,ha.trans hab⟩

theorem sum_bound {f : Fin r → MvPolynomial σ ℚ} (h : ∀ i, Simple w d a (f i)) :
    Simple w d (r*a) (∑ i, f i) := by
  refine ⟨Finset.sup_le fun l hl => ?_,fun m => ?_⟩
  · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (support_sum hl)
    exact (le_weightedTotalDegree w hi).trans (h i).deg
  rw [coeff_sum]
  exact ScaledCoeff.sum (by simp) (fun i _ => (h i).coeff m)

theorem pair_term {i j : σ} :
    Simple w (w i+w j) 1 (X i * X j) := by
  have hN : (X i : MvPolynomial σ ℚ).support.card ≤ 1 := by simp [support_X]
  have h := (Lie.Fits.var (w:=w) (D:=1) i).mul (Lie.Fits.var j) hN
  exact ⟨h.degree,by simpa only [Lie.Cost,one_pow] using h.cost⟩

theorem triple_term {i j l : σ} :
    Simple w (w i+(w j+w l)) 1 (X i * (X j * X l)) := by
  have hN (x : σ) : (X x : MvPolynomial σ ℚ).support.card ≤ 1 := by simp [support_X]
  have h := (Lie.Fits.var (w:=w) (D:=1) i).mul
    ((Lie.Fits.var j).mul (Lie.Fits.var l) (hN j)) (hN i)
  exact ⟨h.degree,by simpa only [Lie.Cost,one_pow] using h.cost⟩

variable (e f : Ind r → σ)

def gradPoly (i : Fin r) : MvPolynomial σ ℚ :=
  (∑ j, X (e (aa i j)) * X (f (xx j))) + ∑ j, X (e (aa j i)) * X (f (xx j))

def pairPoly : MvPolynomial σ ℚ := ∑ i, X (e (yy i)) * X (f (xx i))

def quadPoly : MvPolynomial σ ℚ :=
  ∑ i, ∑ j, X (e (aa i j)) * (X (f (xx i)) * X (f (xx j)))

variable {e f}
variable (he : ∀ i, w (e i) = wt i) (hf : ∀ i, w (f i) = wt i)
include he hf

theorem grad_simple (i : Fin r) : Simple w 2 (r+r) (gradPoly e f i) := by
  unfold gradPoly
  have hh (i j k : Fin r) : Simple w 2 1 (X (e (aa i j)) * X (f (xx k))) := by
    have h := pair_term (w:=w) (i:=e (aa i j)) (j:=f (xx k))
    rw [he,hf] at h
    exact h
  simpa using (sum_bound fun j => hh i j j).add (sum_bound fun j => hh j i j)

theorem pair_simple : Simple w 3 r (pairPoly e f) := by
  have hh (i : Fin r) : Simple w 3 1 (X (e (yy i)) * X (f (xx i))) := by
    have h := pair_term (w:=w) (i:=e (yy i)) (j:=f (xx i))
    rw [he,hf] at h
    exact h
  simpa only [pairPoly,mul_one] using sum_bound hh

theorem quad_simple : Simple w 3 (r*r) (quadPoly e f) := by
  have hh (i j : Fin r) : Simple w 3 1 (X (e (aa i j)) * (X (f (xx i)) * X (f (xx j)))) := by
    have h := triple_term (w:=w) (i:=e (aa i j)) (j:=f (xx i)) (l:=f (xx j))
    rw [he,hf,hf] at h
    exact h
  simpa only [quadPoly,mul_one] using sum_bound (fun i => sum_bound (hh i))

end SarnakK.Hecke.CoordinateInverse.Cubic
