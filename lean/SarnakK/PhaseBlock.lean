module

public import SarnakK.PhasePacket

/-!
# A Fejér bound for any selected set of approximately aligned edges
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Frequency
open MeasureTheory CompactFourier
open scoped Classical BigOperators ComplexConjugate

variable {Ω I J V B : Type} [MeasurableSpace Ω] [Fintype I] [Fintype B]
    {μ : Measure Ω} {A : Finset V} {E : Finset ((↥A × J) × (↥A × J))}
    {Y N C W e : ℝ}

variable (D : EdgeData μ I E Y N C W e) (a : B → ↥A → ℂ) (g : B → I → ℂ)


def packetKernel (k : B × B) (x y : ↥A) :=
  kernel μ (phase (modulated D.z a k))
    (primeDensity D.w (modulated D.χ g k)) x y

structure PacketInput (ε : ℝ) : Prop where
  unit : ∀ i x, ‖a i x‖ = 1
  label : ∀ i p, ‖g i p‖ = 1
  prime : ∀ k : B × B, k.1 ≠ k.2 → ∀ ξ, ‖∑ p, modulated D.χ g k ξ p‖ ≤ ε
  pairInt : ∀ x y p q k, Integrable (fun ξ => D.w ξ *
    pairPhase (modulated D.z a k) (modulated D.χ g k) x y p q ξ) μ
  densityInt : ∀ k, Integrable (primeDensity D.w (modulated D.χ g k)) μ
  separated : ∀ k x y, x ≠ y → kernel μ (phase (modulated D.z a k)) D.b x y = 0

variable {D a g} {ε : ℝ}

def Aligned (D : EdgeData μ I E Y N C W e) (a : B → ↥A → ℂ) (g : B → I → ℂ) : Prop :=
  ∀ x y p q, ((x,q),(y,p)) ∈ E → ∀ i,
    ‖resonance a g x y (D.embed p) (D.embed q) i - 1‖ ≤ 1/2

set_option maxHeartbeats 700000 in
theorem PacketInput.cover (T : PacketInput D a g ε) (h : Aligned D a g) (x y : ↥A) :
    ((Fintype.card B:ℝ)/2)^2 * (Y / N ^ 2 *
      (Overlap.edgeCount E (fun s => s.1.val) x.val y.val : ℝ))
      ≤ ∑ k, packetKernel D a g k x y := by
  let F (p q : I) := ∑ k, pairWeight μ (modulated D.z a k) (modulated D.χ g k) D.w x y p q
  have hf (p q : I) : F p q =
      ‖∑ i, resonance a g x y p q i‖^2 * pairWeight μ D.z D.χ D.w x y p q :=
    packet_weight D.z D.χ D.w a g x y p q (T.pairInt x y p q)
  have hp (p q : I) : 0 ≤ F p q := by
    rw [hf]
    exact mul_nonneg (sq_nonneg _) (D.pairPos _ _ _ _)
  have he (p q : J) (hxy : ((x,q),(y,p)) ∈ E) :
      ((Fintype.card B:ℝ)/2)^2 * (Y/N^2) ≤ F (D.embed p) (D.embed q) := by
    rw [hf]
    apply le_trans (mul_le_mul_of_nonneg_left (D.cover _ _ _ _ hxy) (sq_nonneg _))
    exact mul_le_mul_of_nonneg_right (packet_lower _ (h _ _ _ _ hxy)) (D.pairPos _ _ _ _)
  rw [← mul_assoc]
  apply (Overlap.edge_double_sum_injective E x y D.embed D.embed.injective F hp he).trans_eq
  unfold F
  have heq (p : I) : (∑ q, ∑ k, pairWeight μ (modulated D.z a k)
      (modulated D.χ g k) D.w x y p q) =
      ∑ k, ∑ q, pairWeight μ (modulated D.z a k)
        (modulated D.χ g k) D.w x y p q := Finset.sum_comm
  simp_rw [heq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => pair_integral _ _ _ _ _ (fun p q => T.pairInt x y p q k)

end SarnakK.Frequency
