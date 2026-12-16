module

public import SarnakK.DetectKApply

/-!
# From central factorization in a real Lie group to graph detection

The only hypothesis in this reduction is an estimate for integer
parameter sequences in a nilmanifold. In particular it contains no
number field, flags, graph detection or tower bounds.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Central
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace
open scoped Classical BigOperators commutatorElement Manifold ContDiff

variable {K : Type} [Field K] [NumberField K] {s : ℕ}

theorem Estimate.malcev (h : Estimate (Module.finrank ℚ K) s) (e : Coordinates K) :
    MalcevCentralEstimate e s := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨exponent c,fun _ hu => exponent_tower c hu,
    fun r => Nat.mul_pos hc (pow_pos (Nat.succ_pos _) _),?_⟩
  intro r P L hp hl X M A hg hr hb g F m he
  let _ := X.euclidean
  let _ := X.euclidean_t2
  let _ := X.contractible
  let _ := X.globalChart
  let _ := A.lie_group
  exact A.frame_factors hg he.polynomial he.initial
    (h r P L Module.finrank_pos hb.positive hp hl (A.frame hg) hr (A.frame_rational hg hb)
      (g ∘ e.symm) F m he.correlation)

theorem Estimate.graphs (h : Estimate (Module.finrank ℚ K) s) (e : Coordinates K) :
    Lifting.Bundle.Flag.GraphDetection e s :=
  (h.malcev e).graphs

end SarnakK.PrimeTransfer.MarkWave.Central
