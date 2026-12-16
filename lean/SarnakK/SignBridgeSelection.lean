module

public import SarnakK.SignBridgeChoose
public import SarnakK.SignBridgeSupply
public import SarnakK.WaveRestriction

/-!
# The Gram and conditional row formulation with a cofinal inverse input

The same restricted family of one-bounded waves is used for detection,
finite amplification and weighted cancellation. The short cancellation
needed by the lower of the two bands follows from the cell estimates.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology OrdinaryLaw PrimeTransfer PrimeClasses WeightedDescent
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}
local notation "Test" => (𝓞 K → ℂ)

def gramClass (e : Coordinates K) (P : ℕ) (A T : Finset (𝓞 K))
    (S : Set Test) (δ : ℝ) (m : ℕ) (ε : ℝ) (long : ℝ → Prop) : Prop :=
  GramSteps (fun u : ↥A × ↥(cube e P) => markAt T (u.1.val + u.2.val))
    (fun u => weight .liouville (u.1.val + u.2.val))
    ((fun φ : Test => fun x : ↥(cube e P) => φ x.val) '' S) δ m ε long

def GramAlignment (e : Coordinates K) (Q : BallSupply K)
    (tests : ℕ → Set Test) (k : ℕ) (B : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (j : ℕ) (L c : ℝ) (H : ℕ → ℕ), 1 < L ∧ 0 < c ∧ Tendsto H atTop atTop ∧
    ∀ᶠ P : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      let A := region e (Metric.closedBall 0 (B * P)) X
      ∀ z ∈ A.image (reduceMod K P), gramClass e P (alignedClass P A z) (Q.T P)
        (tests k) δ m ε (LongScore e (tests j) (Q.T P) P (H P) (P*X) L c ε)

theorem GramAlignment.conditional {e : Coordinates K} {Q : BallSupply K}
    {tests : ℕ → Set Test} {k : ℕ} {B : ℝ}
    (h : GramAlignment e Q tests k B) : ConditionalAlignment e Q tests k B := by
  intro δ hδ m ε hε
  obtain ⟨j,L,c,H,hL,hc,hH,hm⟩ := h δ hδ m ε hε
  refine ⟨j,L,c,H,hL,hc,hH,?_⟩
  filter_upwards [hm] with P hp
  filter_upwards [hp] with X hx A z hz
  have hg := hx z hz
  unfold gramClass at hg
  unfold conditionalClass
  exact hg.conditional hε

def GramSigns (K : Type) [Field K] [NumberField K]
    (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ e : Coordinates K, LocalUniformity e →
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
      ∀ Q : BallSupply K, Metric.ball (1 : mixedEmbedding.mixedSpace K) Q.r ⊆ G →
        ∀ k B, 0 < B → GramAlignment e Q (pulledTests e W) k B

theorem GramSigns.bands (h : GramSigns K W)
    (hl : ∀ e : Coordinates K, ∃ A : BallSupply K, A.WaveCells e (pulledTests e W)) :
    WeightedBands K W := by
  intro e hu
  obtain ⟨G,hG,hg⟩ := h e hu
  obtain ⟨A,ha⟩ := hl e
  have hd := maximalTestDecay_of_sparse
    (sparse_of_separated (A.sparse_of_cells e (A.levels_of_waves e ha)))
  exact ⟨G,hG,fun Q hQ k B hb => (hg Q hQ k B hb).conditional.aligned hd⟩

theorem both_of_cofinal_gram
    (hi : ∀ s : ℕ, ∃ t ≥ s, IntervalInverse W t)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (hl : Hypothesis K → ∀ e : Coordinates K, ∃ A : BallSupply K,
      A.WaveCells e (pulledTests e W))
    (hf : Hypothesis K → PrefixRecovery K)
    (ht : Hypothesis K → GramSigns K (unitWaves W)) : Theorem12 K ∧ Theorem11 K := by
  have hw (h : Hypothesis K) (e : Coordinates K) :
      ∃ A : BallSupply K, A.WaveCells e (pulledTests e (unitWaves W)) := by
    obtain ⟨A,hA⟩ := hl h e
    exact ⟨A,unitWaves_cells hA⟩
  exact both_of_waves_and_prefix (W := unitWaves W)
    (fun r hr => unitWaves_inverse (inverse_of_cofinal hi r hr)) hm hv hw hf
    (fun h => ((ht h).bands (hw h)).weighted unitWaves_bounded)

end SarnakK.Hecke
