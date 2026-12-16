module

public import SarnakK.SignBridgePadBound
public import SarnakK.SignBridgeSelection

/-!
# A dyadic lower level suffices at every sampling scale

The longer score is measured against the original sampling radius
and original top primes. The side is enlarged only for the alignment
and the intervening weighted descent.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology OrdinaryLaw PrimeTransfer PrimeClasses WeightedDescent
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}
local notation "Test" => (𝓞 K → ℂ)
local notation "dK" => Module.finrank ℚ K

def DyadicGramAlignment (e : Coordinates K) (Q : BallSupply K)
    (tests : ℕ → Set Test) (k : ℕ) (B : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (j : ℕ) (L c : ℝ) (H : ℕ → ℕ), 1 < L ∧ 0 < c ∧ Tendsto H atTop atTop ∧
    ∀ᶠ P : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      let A := region e (Metric.closedBall 0 (B * P)) X
      ∀ z ∈ A.image (reduceMod K (paddedSide P)),
        gramClass e (paddedSide P) (alignedClass (paddedSide P) A z)
          (Q.T P) (padWord e P '' tests k) δ m ε
          (LongScore e (tests j) (Q.T P) P (H P) (P*X) L c ε)

set_option maxHeartbeats 1500000 in
theorem DyadicGramAlignment.centre {e : Coordinates K} {Q : BallSupply K}
    {tests : ℕ → Set Test} {k : ℕ} {B : ℝ} (h : DyadicGramAlignment e Q tests k B)
    (hb : 0 < B) (hd : MaximalTestDecay e tests)
    (hs : ∀ φ ∈ tests k, ∀ x, ‖φ x‖ ≤ 1) : CentreBound e Q (tests k) B := by
  intro δ hδ
  obtain ⟨m,ε,hε,hdes⟩ := padded_descent e Q hs (half_pos hδ)
  obtain ⟨j,L,c,H,hL,hc,hH,hrow⟩ := h ((δ/2)/2^dK) (by positivity) m ε hε
  have hmax := regularLocal_of_shortBoxDecay (hd j (2*(4*L)) (by linarith only [hL]))
  have hscore := longScore_bound e (tests j) hL hc hε hmax Q.T
    (eventually_atTop.mpr Q.nonempty_tail)
    (fun P p hp => ⟨(Q.bounds P p hp).1,(Q.bounds P p hp).2.2⟩)
    (fun P hp _ p ht _ hmul => dyadic_mem_annulus_of_mul hp (zero_lt_one.trans hL)
      (Q.scaled P p ht) hmul) hH
  filter_upwards [hdes,hrow,hscore,eventually_gt_atTop (0:ℕ)] with P hp hr hsc hP
  filter_upwards [hr,hsc,upper_centres e hb hP] with X hx hv hu φ hφ
  let A := region e (Metric.closedBall 0 (B * P)) X
  refine (sum_aligned_classes (paddedSide P) A (fun n => markedSignSum e (Q.T P) P n (φ n))
    (δ/2) ?_).trans ((mul_le_mul_of_nonneg_right hu (half_pos hδ).le).trans_eq (by ring))
  intro z hz
  have hn : (alignedClass (paddedSide P) A z).Nonempty := by
    obtain ⟨n,h₁,h₂⟩ := Finset.mem_image.mp hz
    exact ⟨n,Finset.mem_filter.mpr ⟨h₁,h₂⟩⟩
  have hh := hx z hz
  unfold gramClass at hh
  exact hp _ hn ((hh.conditional hε).descent hv) φ hφ

def DyadicGramSigns (K : Type) [Field K] [NumberField K] (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ e : Coordinates K, LocalUniformity e →
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
      ∀ Q : BallSupply K, Metric.ball (1 : mixedEmbedding.mixedSpace K) Q.r ⊆ G →
        ∀ k B, 0 < B → DyadicGramAlignment e Q (pulledTests e W) k B

theorem DyadicGramSigns.finite (h : DyadicGramSigns K W) (hw : BoundedWaves W)
    (hl : ∀ e : Coordinates K, ∃ A : BallSupply K, A.WaveCells e (pulledTests e W)) :
    FiniteWeightedSigns K W := by
  intro e hu
  obtain ⟨G,hG,hg⟩ := h e hu
  obtain ⟨A,ha⟩ := hl e
  have hd := maximalTestDecay_of_sparse
    (sparse_of_separated (A.sparse_of_cells e (A.levels_of_waves e ha)))
  exact ⟨G,hG,fun Q hQ k B hb => (hg Q hQ k B hb).centre hb hd (hw.pulled e k)⟩

end SarnakK.Hecke
