module

public import SarnakK.SignBridgeBands
public import SarnakK.SignBridgeModel
public import SarnakK.SignBridgeScore

/-!
# From conditional row estimates to ordinary weighted signs

The ball used in the finite amplification can differ from the ball
in the weighted sampling law. Only the unweighted maximal estimates
are passed between the two arguments. Complexity, cost and annular
width are chosen before either scale in the conditioning argument.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology OrdinaryLaw PrimeTransfer PrimeClasses WeightedDescent
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}
local notation "Test" => (𝓞 K → ℂ)

def conditionalClass (e : Coordinates K) (P : ℕ) (A T : Finset (𝓞 K))
    (S : Set Test) (δ : ℝ) (m : ℕ) (ε : ℝ) (long : ℝ → Prop) : Prop :=
  ConditionalSteps (fun u : ↥A × ↥(cube e P) => markAt T (u.1.val + u.2.val))
    (fun u => weight .liouville (u.1.val + u.2.val))
    ((fun φ : Test => fun x : ↥(cube e P) => φ x.val) '' S) δ m ε long

def ConditionalAlignment (e : Coordinates K) (Q : BallSupply K)
    (tests : ℕ → Set Test) (k : ℕ) (B : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (j : ℕ) (L c : ℝ) (H : ℕ → ℕ), 1 < L ∧ 0 < c ∧ Tendsto H atTop atTop ∧
    ∀ᶠ P : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      let A := region e (Metric.closedBall 0 (B * P)) X
      ∀ z ∈ A.image (reduceMod K P), conditionalClass e P (alignedClass P A z) (Q.T P)
        (tests k) δ m ε (LongScore e (tests j) (Q.T P) P (H P) (P*X) L c ε)

theorem ConditionalAlignment.aligned {e : Coordinates K} {Q : BallSupply K}
    {tests : ℕ → Set Test} {k : ℕ} {B : ℝ}
    (h : ConditionalAlignment e Q tests k B) (hd : MaximalTestDecay e tests) :
    AlignedSteps e Q (tests k) B := by
  intro δ hδ m ε hε
  obtain ⟨j,L,c,H,hL,hc,hH,hmodel⟩ := h δ hδ m ε hε
  have hmax := regularLocal_of_shortBoxDecay (hd j (2*(4*L)) (by linarith only [hL]))
  have hscore := longScore_bound e (tests j) hL hc hε hmax Q.T
    (eventually_atTop.mpr Q.nonempty_tail)
    (fun P p hp => ⟨(Q.bounds P p hp).1,(Q.bounds P p hp).2.2⟩)
    (fun P hp _ p ht _ hmul => dyadic_mem_annulus_of_mul hp (zero_lt_one.trans hL)
      (Q.scaled P p ht) hmul) hH
  filter_upwards [hmodel,hscore] with P hm hs
  filter_upwards [hm,hs] with X hm' hs' A z hz
  have hrow := hm' z hz
  unfold conditionalClass at hrow
  unfold alignedBands
  exact hrow.descent hs'

def ConditionalSigns (K : Type) [Field K] [NumberField K]
    (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ e : Coordinates K, LocalUniformity e →
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
      ∀ Q : BallSupply K, Metric.ball (1 : mixedEmbedding.mixedSpace K) Q.r ⊆ G →
        ∀ k B, 0 < B → ConditionalAlignment e Q (pulledTests e W) k B

theorem ConditionalSigns.bands (h : ConditionalSigns K W)
    (hl : ∀ e : Coordinates K, ∃ A : BallSupply K, DyadicLevels A.T e (pulledTests e W)) :
    WeightedBands K W := by
  intro e hu
  obtain ⟨G,hG,hg⟩ := h e hu
  obtain ⟨A,ha⟩ := hl e
  have hd := maximalTestDecay_of_sparse
    (sparse_of_separated (sparse_of_levels A.T e A.lower A.inj A.bounds ha))
  exact ⟨G,hG,fun Q hQ k B hb => (hg Q hQ k B hb).aligned hd⟩

theorem both_of_conditional_signs (hw : BoundedWaves W)
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (hl : Hypothesis K → ∀ e : Coordinates K, ∃ A : BallSupply K,
      DyadicLevels A.T e (pulledTests e W))
    (hf : Hypothesis K → TraceRecovery K)
    (ht : Hypothesis K → ConditionalSigns K W) : Theorem12 K ∧ Theorem11 K :=
  both_of_aligned_bands hw hi hm hv hl hf (fun h => (ht h).bands (hl h))

end SarnakK.Hecke
