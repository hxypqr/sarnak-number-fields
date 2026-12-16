module

public import SarnakK.SignBridgeAligned
public import SarnakK.SignBridgeWindow

/-!
# From a pair of bands on aligned boxes to the weighted sign envelope

The upper bound on the number of centres is uniform after fixing P.
This order of limits matches sampling an ordinary law at each fixed
prime scale. The selected residue class can depend on the radius.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory OrdinaryLaw PrimeTransfer PrimeClasses
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}
local notation "Test" => (𝓞 K → ℂ)
local notation "dK" => Module.finrank ℚ K

theorem upper_centres (e : Coordinates K) {B : ℝ} (hb : 0 < B) {P : ℕ} (hp : 0 < P) :
    ∀ᶠ X : ℝ in atTop, ((region e (Metric.closedBall 0 (B * P)) X).card : ℝ) ≤
      2 * ((2 * B)^dK * (P : ℝ)^dK) * X^dK := by
  have h : 0 < B * (P : ℝ) := by positivity
  have ht := (centred_side_limit h).pow dK
  have hh : (2 * (B * (P : ℝ)))^dK < 2 * ((2 * B)^dK * (P : ℝ)^dK) := by
    rw [← mul_assoc, mul_pow (2 * B)]
    linarith only [show 0 < (2 * B)^dK * (P : ℝ)^dK by positivity]
  filter_upwards [(tendsto_order.mp ht).2 _ hh,eventually_gt_atTop 0] with X hX hx
  rw [region_closedBox e h.le hx,centredBox_card,Nat.cast_pow]
  rw [div_pow] at hX
  exact ((div_lt_iff₀ (pow_pos hx _)).mp hX).le

theorem BoundedWaves.pulled (h : BoundedWaves W) (e : Coordinates K) (c : ℕ) :
    ∀ φ ∈ pulledTests e W c, ∀ i, ‖φ i‖ ≤ 1 := by
  intro φ hφ i
  rcases hφ with rfl | ⟨H,w,hw,rfl⟩
  · simp
  · exact h c w hw _

def AlignedSteps (e : Coordinates K) (Q : BallSupply K) (S : Set Test) (B : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ P : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      let A := region e (Metric.closedBall 0 (B * P)) X
      ∀ z ∈ A.image (reduceMod K P), alignedBands e P (alignedClass P A z) (Q.T P) S δ m ε

theorem AlignedSteps.centre {e : Coordinates K} {Q : BallSupply K} {S : Set Test} {B : ℝ}
    (h : AlignedSteps e Q S B) (hS : ∀ φ ∈ S, ∀ i, ‖φ i‖ ≤ 1) (hb : 0 < B) :
    CentreBound e Q S B := by
  intro δ hδ
  obtain ⟨m,ε,hε,hdes⟩ := aligned_descent e Q hS (half_pos hδ)
  filter_upwards [hdes,h (δ/2) (half_pos hδ) m ε hε,eventually_gt_atTop 0] with P hd hs hp
  filter_upwards [hs,upper_centres e hb hp] with X hx hu φ hφ
  let A := region e (Metric.closedBall 0 (B * P)) X
  refine (sum_aligned_classes P A (fun n => markedSignSum e (Q.T P) P n (φ n)) (δ/2)
    ?_).trans ((mul_le_mul_of_nonneg_right hu (half_pos hδ).le).trans_eq (by ring))
  intro z hz
  have hn : (alignedClass P A z).Nonempty := by
    obtain ⟨n,h₁,h₂⟩ := Finset.mem_image.mp hz
    exact ⟨n,Finset.mem_filter.mpr ⟨h₁,h₂⟩⟩
  exact hd _ hn (hx z hz) φ hφ

def WeightedBands (K : Type) [Field K] [NumberField K]
    (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ e : Coordinates K, LocalUniformity e →
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
      ∀ Q : BallSupply K, Metric.ball (1 : mixedEmbedding.mixedSpace K) Q.r ⊆ G →
        ∀ c B, 0 < B → AlignedSteps e Q (pulledTests e W c) B

theorem WeightedBands.finite (h : WeightedBands K W) (hw : BoundedWaves W) :
    FiniteWeightedSigns K W := by
  intro e hl
  obtain ⟨G,hG,hg⟩ := h e hl
  exact ⟨G,hG,fun Q hQ c B hb => (hg Q hQ c B hb).centre (hw.pulled e c) hb⟩

theorem WeightedBands.weighted (h : WeightedBands K W) (hw : BoundedWaves W) :
    WeightedSigns K W := (h.finite hw).weighted hw

theorem both_of_aligned_bands (hw : BoundedWaves W)
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (hl : Hypothesis K → ∀ e : Coordinates K, ∃ A : BallSupply K,
      DyadicLevels A.T e (pulledTests e W))
    (hf : Hypothesis K → TraceRecovery K)
    (ht : Hypothesis K → WeightedBands K W) : Theorem12 K ∧ Theorem11 K :=
  both_of_trace_estimates hi hm hv hl hf (fun h => (ht h).weighted hw)

end SarnakK.Hecke
