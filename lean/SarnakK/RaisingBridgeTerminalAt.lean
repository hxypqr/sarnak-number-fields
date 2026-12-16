module

public import SarnakK.HeckeBridgeMeshChain

/-!
# Localizing the terminal assertion in the height parameter

The terminal wave construction can use a further restriction on
the radius. A vacuous restriction gives the qualitative form for
the unrestricted mesh chain.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer Amplification
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def BallSupply.MeshTerminalAt (A : BallSupply K) (e : Coordinates K)
    (S : Set (𝓞 K → ℂ)) (good : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ L : ℝ, 1 < L → ∀ D : ℕ, 1 < D → ∃ B J : ℕ, D ≤ B ∧ 2 ≤ J ∧
  ∀ M R η : ℝ, 0 < M → 0 < R → 0 < η → ∀ d : Parameters J (2*(M+1)) R η,
  ∀ k : ℕ, ∃ ξ : ℝ, 0 < ξ ∧ ∀ c : ℝ, 0 < c → ∃ C G : ℝ, 0 ≤ C ∧ 0 ≤ G ∧
  ∀ᶠ t : ℕ in atTop, ∀ h : ℕ, (∃ a : ℕ, h=2^a) → t^8 ≤ h → h ≤ (t+1)^19 → h ≤ 2^t →
    D^7 ≤ t → ∀ Y : ℝ, gridRadius K (D*t) ≤ Y → good D t Y →
    A.TerminalWaves d ξ c C G (4*L) (h*Y) D t (B*t) (cutMesh e S k (3*L) Y h)

theorem BallSupply.MeshTerminalAt.unrestricted {A : BallSupply K} {e : Coordinates K}
    {S : Set (𝓞 K → ℂ)} (h : A.MeshTerminalAt e S (fun _ _ _ => True)) :
    A.MeshTerminal e S := by
  intro L hL D hD
  obtain ⟨B,J,hB,hJ,h₁⟩ := h L hL D hD
  refine ⟨B,J,hB,hJ,?_⟩
  intro M R η hM hR hη d k
  obtain ⟨ξ,hξ,h₂⟩ := h₁ M R η hM hR hη d k
  refine ⟨ξ,hξ,?_⟩
  intro c hc
  obtain ⟨C,G,hC,hG,h₃⟩ := h₂ c hc
  refine ⟨C,G,hC,hG,?_⟩
  filter_upwards [h₃] with t ht
  intro h hh hlow hhigh hle hD'
  exact Eventually.of_forall fun Y hY => ht h hh hlow hhigh hle hD' Y hY trivial

end SarnakK.Hecke
