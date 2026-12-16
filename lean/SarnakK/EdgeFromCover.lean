module

public import SarnakK.EdgeCover

/-!
# Realizing edge and quotient comparison data on the full dual
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Frequency
open MeasureTheory CompactFourier
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [μ.WeaklyRegular]

variable [SecondCountableTopology G]
    {V I J : Type} [Fintype I] {A : Finset V} {E : Finset ((↥A × J) × (↥A × J))}
    {Y N C W e : ℝ}

variable {μ} (D : FourierCover μ I E Y N C W e)
    [MeasurableSpace (G →ₜ* Circle)] [DiscreteMeasurableSpace (G →ₜ* Circle)]

set_option maxHeartbeats 1400000 in
def FourierCover.data : EdgeData (Measure.count (α:=G →ₜ* Circle)) I E Y N C W e where
  embed := D.embed
  z := modes D.X
  χ := amp μ D.v D.P (fun i => D.a i)
  w := spectrum μ D.k
  b := spectrum μ D.k
  main := D.main
  meas _ := fun _ _ => DiscreteMeasurableSpace.forall_measurableSet _
  unit _ _ := Circle.norm_coe _
  nonneg _ := sq_nonneg _
  upper _ := le_rfl
  prime := D.prime
  pairInt x y p q := count_int (weighted_pair μ D.sep D.k D.v D.hk D.hv D.X D.P
    (fun i => (D.a i:ℂ)) x y p q).summable
  densityInt := amp_integrable μ D.sep D.k D.v D.hv D.P (fun i => D.a i)
  mainInt := D.control.1
  smoothInt := count_int (parseval μ D.sep D.k).summable
  totalMain := D.control.2
  totalSmooth := (count_sum (parseval μ D.sep D.k)).trans_le D.energy
  separated x y h := by
    simpa only [mul_one] using modes_orthogonal μ D.sep D.k D.hk D.X x y
      (D.separated x y h) (fun _ => 1)
  pairPos x y p q := by
    rw [D.weight]
    exact mul_nonneg (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (D.nonneg _) (D.nonneg _))
  cover x y p q h := by
    rw [D.weight]
    exact D.cover x y p q h

variable {H : Type} [CommGroup H] [Fintype H]

set_option maxHeartbeats 1400000 in
omit [Fintype H] in
theorem FourierCover.twists (g : I → H) (f : ↥A → H)
    (h : ∀ (ψ : DualLabels H) ξ, ‖∑ p, amp μ D.v D.P
      (fun i => (D.a i:ℂ) * ψ (Additive.ofMul (g i)⁻¹)) ξ p‖ ≤
        principalPart D.main ψ ξ + e) :
    TwistInput D.data f g := by
  have he (ψ : DualLabels H) : twist D.data.χ (fun i => (g i)⁻¹) ψ =
      amp μ D.v D.P (fun i => (D.a i:ℂ) * ψ (Additive.ofMul (g i)⁻¹)) :=
    amp_twist μ D.v D.P (fun i => D.a i) _ _
  refine ⟨fun ψ ξ => ?_,fun x y p q ψ => ?_,fun ψ => ?_,fun ψ x y hxy => ?_⟩
  · rw [he]
    exact h ψ ξ
  · rw [he]
    let a (i : I) := (D.a i:ℂ) * ψ (Additive.ofMul (g i)⁻¹)

    let b (j : ↥A) := ψ (Additive.ofMul (f j))
    have hs := weighted_pair μ D.sep D.k D.v D.hk D.hv D.X (fun r : ↥A × I => D.P r.2)
      (fun r => b r.1 * a r.2) x y (x,p) (y,q)
    refine count_int (hs.summable.congr fun ξ => ?_)
    change _ = spectrum μ D.k ξ * pairPhase (fun ξ j => modes D.X ξ j * b j)
      (amp μ D.v D.P a) x y p q ξ
    simp only [pairPhase,amp,mul_assoc,mul_left_comm]
  · rw [he]
    exact amp_integrable μ D.sep D.k D.v D.hv D.P _
  · exact modes_orthogonal μ D.sep D.k D.hk D.X x y (D.separated x y hxy)
      (fun j => ψ (Additive.ofMul (f j)))

end SarnakK.Frequency
