module

public import SarnakK.PhaseShift
public import SarnakK.EdgeJoint

/-!
# Fourier exclusion for arbitrary selected edges and arbitrary vertex phases
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K

variable (R : ArchPeriod K) [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]


open SimLift ColourMatrix Filter
variable {U : BallSupply K} {Q : ℕ} {Z P : Finset (𝓞 K)}
    {E : Arcs Z P} {r A Y D L ε e δ ρ C W : ℝ}
    {s : R.Smear μ r A} {M : (R.Torus →ₜ* Circle) → ℝ}


def PacketBound (E : Arcs Z P) (Y C W δ ρ ε : ℝ) : Prop :=
  ∀ {B : Type} [Fintype B], 0 < (Fintype.card B:ℝ) →
    ∀ χ : B → R.Torus →ₜ* Circle, (∀ i j, i ≠ j →
      R.Calm δ (χ i / χ j) ∧ R.Fast ρ (χ i / χ j)) →
    ∀ a : B → ↥Z → ℂ, (∀ i x, ‖a i x‖ = 1) →
    ∀ F ⊆ E, (∀ x y p q, ((x,q),(y,p)) ∈ F → ∀ i,
      ‖a i x * (χ i (R.point p.val):ℂ) * conj (a i y * (χ i (R.point q.val):ℂ)) - 1‖ ≤ 1/2) →
      Y/(P.card:ℝ)^2 * (F.card:ℝ) ≤
        4*(C/(Fintype.card B:ℝ)*(Z.card:ℝ)^2 + ε^2*W*Z.card)

variable {R μ}

set_option maxHeartbeats 2200000 in
theorem TestBounds.packet {η : ℝ} (h : R.TestBounds μ U Q s M D L ε e)
    (hp : TestPositions s U Q E Y)
    (hc : (∑' ξ, 2*M ξ^2) ≤ C) (hw : A*(r⁻¹)^dK ≤ W)
    (hs : R.ShiftBound μ U Q s.k δ ρ η) (he : 2*e^2 ≤ η^2) :
    R.PacketBound E Y C W δ ρ η := by
  let : MeasurableSpace (R.Torus →ₜ* Circle) := ⊤
  let : DiscreteMeasurableSpace (R.Torus →ₜ* Circle) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  intro B hB hb χ hχ a ha F hF hal
  have hf : TestPositions s U Q F Y :=
    ⟨hp.sub,hp.apart,fun x y p q he => hp.edge x y p q (hF he)⟩
  let T := h.cover hf
  let G : FourierCover μ ↥(U.T Q) F Y P.card C W e :=
    { T with total := T.total.trans hc, energy := T.energy.trans hw }
  let g (i : B) (p : ↥(U.T Q)) := (χ i (R.point p.val):ℂ)
  have hx : PacketInput G.data a g η := by
    apply G.packet a g ha (fun i p => Circle.norm_coe _)
    intro i j hij ξ
    obtain ⟨h₀,h₁⟩ := hχ i j hij
    have heq (p : ↥(U.T Q)) :
        g i p * conj (g j p) = ((χ i / χ j) (R.point p.val) : ℂ) := by
      change _ = ((χ i (R.point p.val) / χ j (R.point p.val) : Circle):ℂ)
      simp only [div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,g]
    simp_rw [heq]
    exact hs _ h₀ h₁ ξ
  exact hx.full he hal hb

end SarnakK.PrimeTransfer.ArchPeriod
