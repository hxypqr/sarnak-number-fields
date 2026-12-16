module

public import SarnakK.DetectKCommutativeEstimate

/-!
# Restricting the remaining central estimate to noncommutative groups

The commutative case, in arbitrary filtration degree, uses only the
finite Fourier argument and the Weyl inverse theorem proved above.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Central
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace
open scoped Classical BigOperators commutatorElement Manifold ContDiff

variable {K : Type} [Field K] [NumberField K] {s : ℕ}


def NonabelianEstimate (ℓ s : ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ r P L, 0 < ℓ → 0 < s → 11 ≤ P → P^exponent c r ≤ L →
    ∀ {G I : Type} [Group G] [Fintype I] [TopologicalSpace G] [T2Space G]
      [ContractibleSpace G] [ChartedSpace (I → ℝ) G] [LieGroup 𝓘(ℝ, I → ℝ) ∞ G]
      (B : Frame G I), Fintype.card I ≤ r → B.Rational s P → (¬∀ x y : G, Commute x y) →
    ∀ (g : Parameters ℓ → G) F m, B.Correlation P L g F m → B.Factored (P^exponent c r) L g

theorem Estimate.nonabelian {ℓ : ℕ} (h : Estimate ℓ s) : NonabelianEstimate ℓ s := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,fun r P L hl hs hp hL _ _ _ _ _ _ _ _ _ B hr hb _ =>
    h r P L hl hs hp hL B hr hb⟩

open PolynomialSpace.CentralData

set_option maxHeartbeats 900000 in
theorem NonabelianEstimate.adapted (h : NonabelianEstimate (Module.finrank ℚ K) s)
    (e : Coordinates K) : AdaptedCentralEstimate e s := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨E,hE⟩ := commuting_estimate e s
  let D (r : ℕ) := (2+bracketPrice s r)*exponent c r
  have hd (r : ℕ) : 0 < D r :=
    Nat.mul_pos (by omega) (Nat.mul_pos hc (pow_pos (Nat.succ_pos _) _))
  refine ⟨fun r => D r + abelianExponent E r,?_,fun r => Nat.add_pos_left (hd r) _,?_⟩
  · intro u hu
    exact (((TowerBound.const 2).add (bracketPrice_tower hu)).mul
      (exponent_tower c hu)).add (abelianExponent_tower E hu)
  intro r M N L hm hn hl X A hg hr _ _ _ g F m he
  have hN : 0 < N := by omega
  by_cases hcomm : ∀ x y : X.G, Commute x y
  · have hw : N^abelianExponent E r ≤ N^(D r + abelianExponent E r) :=
      Nat.pow_le_pow_right hN (Nat.le_add_left _ _)
    exact (hE r N L (by omega) (hw.trans hl) A hg hr hcomm g F m he).mono hw
  let P := N^(2+bracketPrice s r)
  have hp : 1+N ≤ P := by
    have hh : 1+N ≤ N^2 := by nlinarith
    exact hh.trans (Nat.pow_le_pow_right hN (Nat.le_add_right _ _))
  have hb : M^bracketPrice s r ≤ P :=
    (Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right hN (Nat.le_add_left _ _))
  have hw : P^exponent c r ≤ N^(D r + abelianExponent E r) := by
    unfold P
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hN (Nat.le_add_right _ _)
  have hB := A.basis hg hr (by omega) hb
  have hF := he.malcev hN hp
  let _ := X.euclidean
  let _ := X.euclidean_t2
  let _ := X.contractible
  let _ := X.globalChart
  let _ := A.lie_group
  exact (A.frame_factors hg he.polynomial he.initial
    (h r P L Module.finrank_pos hB.positive (by omega) (hw.trans hl) (A.frame hg)
      hr (A.frame_rational hg hB) hcomm (g ∘ e.symm) F m hF.correlation)).mono hw

theorem NonabelianEstimate.central (h : NonabelianEstimate (Module.finrank ℚ K) s)
    (e : Coordinates K) : CentralEstimate e s :=
  (h.adapted e).intrinsic.metric.integral.central

theorem NonabelianEstimate.graphs (h : NonabelianEstimate (Module.finrank ℚ K) s)
    (e : Coordinates K) : Lifting.Bundle.Flag.GraphDetection e s :=
  (h.adapted e).graphs

theorem nonabelian_square
    (h : ∀ d : ℕ, 2 ≤ d → NonabelianEstimate (Module.finrank ℚ K) (d^2))
    (e : Coordinates K) (d : ℕ) : CentralEstimate e (d*d) := by
  rw [← pow_two]
  obtain _ | _ | d := d
  · simpa using (integral_degree_zero e).central
  · simpa using (integral_degree_one e).central
  exact (h _ (by omega)).central e

end SarnakK.PrimeTransfer.MarkWave.Central
