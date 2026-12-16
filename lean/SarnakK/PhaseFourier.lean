module

public import SarnakK.PhaseDensity
public import SarnakK.EdgeFromCover

/-!
# Realizing the packet estimate for the period torus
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
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [μ.WeaklyRegular]
    [SecondCountableTopology G]
    {V I J B : Type} [Fintype I] {A : Finset V} {E : Finset ((↥A × J) × (↥A × J))}
    {Y N C W e ε : ℝ}

variable (D : FourierCover μ I E Y N C W e)
    [MeasurableSpace (G →ₜ* Circle)] [DiscreteMeasurableSpace (G →ₜ* Circle)]

set_option maxHeartbeats 1200000 in
theorem FourierCover.packet (a : B → ↥A → ℂ) (g : B → I → ℂ)
    (ha : ∀ i x, ‖a i x‖ = 1) (hg : ∀ i p, ‖g i p‖ = 1)
    (h : ∀ i j : B, i ≠ j → ∀ ξ, ‖∑ p, amp μ D.v D.P
        (fun p => (D.a p:ℂ) * (g i p * conj (g j p))) ξ p‖ ≤ ε) :
    PacketInput D.data a g ε := by
  have he (k : B × B) : modulated D.data.χ g k =
      amp μ D.v D.P (fun p => (D.a p:ℂ) * (g k.1 p * conj (g k.2 p))) := by
    funext ξ p
    change amp μ D.v D.P (fun i => D.a i) ξ p * _ = _
    simp only [amp,mul_assoc]
  refine ⟨ha,hg,fun k hk ξ => ?_,fun x y p q k => ?_,fun k => ?_,fun k x y hxy => ?_⟩
  · rw [he]
    exact h _ _ hk ξ
  · rw [he]
    let α (i : I) := (D.a i:ℂ) * (g k.1 i * conj (g k.2 i))
    let β (j : ↥A) := a k.1 j * conj (a k.2 j)
    have hs := weighted_pair μ D.sep D.k D.v D.hk D.hv D.X (fun r : ↥A × I => D.P r.2)
      (fun r => β r.1 * α r.2) x y (x,p) (y,q)
    refine count_int (hs.summable.congr fun ξ => ?_)
    change _ = spectrum μ D.k ξ * pairPhase (fun ξ j => modes D.X ξ j * β j)
      (amp μ D.v D.P α) x y p q ξ
    simp only [pairPhase,amp,mul_assoc,mul_left_comm]
  · rw [he]
    exact amp_integrable μ D.sep D.k D.v D.hv D.P _
  exact modes_orthogonal μ D.sep D.k D.hk D.X x y (D.separated x y hxy)
    (fun j => a k.1 j * conj (a k.2 j))

end SarnakK.Frequency
