module

public import SarnakK.SignBridgeCapacity
public import SarnakK.SignBridgeOmitted
public import SarnakK.SignBridgeFour
public import SarnakK.SignBridgeDyadic

/-!
# A harmonic arithmetic criterion for the ordinary sign endpoint

The sampling window is truncated before choosing the descent length.
A common Gram selection is made on the two paired levels. The radius
in the final unweighted estimate grows by the ratio of the bands,
while the top prime scale remains fixed in the inner limit.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology OrdinaryLaw PrimeTransfer PrimeClasses WeightedDescent
open WeightedDescent.Harmonic
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}
local notation "Test" => (𝓞 K → ℂ)
local notation "dK" => Module.finrank ℚ K

def HarmonicRows (e : Coordinates K) (Q : BallSupply K) (tests : ℕ → Set Test)
    (k : ℕ) (B : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ L : ℝ, 1 < L → ∃ M : ℝ, 0 < M ∧ (2*L / (B/2))^dK ≤ M ∧
  ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (j d : ℕ) (R c C b : ℝ) (U : BallSupply K) (H : ℕ → ℕ),
    1 < R ∧ 0 < c ∧ 0 < C ∧ 0 < b ∧ Tendsto H atTop atTop ∧
    ∀ D : ℕ, 1 < D → ∀ᶠ P : ℕ in atTop, ∃ hP : 0 < P,
    ∃ ℓ ≤ bandIndex P, ∃ u : Fin 4 → ℕ, (∀ a, u a = 0 ∨ u a = ℓ) ∧
    ∃ Z : GramBoxes e P d,
    ∀ U' : ∀ a, AuxiliaryBands ↥(candidateRange D P) (2^Z.m a) (Q.T P),
    (∀ a i, (U' a).P i = U.T (2^(i.val - u a))) →
    ∀ᶠ X : ℝ in atTop,
      let A := region e (Metric.closedBall 0 (B * P)) X
      ∀ z ∈ A.image (reduceMod K (paddedSide P)),
        Program Z U' X b (hP.trans_le (paddedSide_ge P)) A z
          (annulus K (2*L) (P*X)) (padWord e P '' tests k)
          (LongScore e (tests j) (Q.T P) P (H P) (P*(2^ℓ*X)) R c ε) M δ ε C m

set_option maxHeartbeats 2200000 in
theorem HarmonicRows.centre {e : Coordinates K} {Q : BallSupply K}
    {tests : ℕ → Set Test} {k : ℕ} {B : ℝ} (h : HarmonicRows e Q tests k B)
    (hb : 0 < B) (hd : MaximalTestDecay e tests)
    (hs : ∀ φ ∈ tests k, ∀ x, ‖φ x‖ ≤ 1) : CentreBound e Q (tests k) B := by
  intro η hη
  let δ := (η/4)/2^dK
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨L,hL,htail⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (omitted_bound e Q hb (show 0 < 2*δ by positivity))).exists
  obtain ⟨M,hM,hinit,hrow⟩ := h δ hδ L hL
  obtain ⟨m,ε,he⟩ := budget_exists hM hδ
  obtain ⟨j,d,R,c,C,b,U,H,hR,hc,hC,hb',hH,hr⟩ := hrow m ε he.precision
  obtain ⟨D,hD,hg⟩ := Q.four_gram U e d hb' hM (div_pos (half_pos he.precision) hC)
  have hmax := regularLocal_of_shortBoxDecay (hd j (2*(4*R)) (by linarith only [hR]))
  have hlong := longScore_bound e (tests j) hR hc he.precision hmax Q.T
    (eventually_atTop.mpr Q.nonempty_tail)
    (fun P p hp => ⟨(Q.bounds P p hp).1,(Q.bounds P p hp).2.2⟩)
    (fun P hp _ p ht _ hmul => dyadic_mem_annulus_of_mul hp (zero_lt_one.trans hR)
      (Q.scaled P p ht) hmul) hH
  filter_upwards [htail,hg,hr D hD,hlong] with P ht hg' hp hl
  obtain ⟨hP,ℓ,hℓ,u,hu,Z,hz⟩ := hp
  obtain ⟨V,hV,hgram⟩ := hg' ℓ hℓ u hu Z
  have hshift : Tendsto (fun X : ℝ => 2^ℓ*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  filter_upwards [ht,hgram,hz V hV,hshift.eventually hl,upper_centres e hb hP,
    initial_size e hb (by linarith only [hL] : 0 < 2*L) hinit hP (hP.trans_le (paddedSide_ge P))]
    with X htx hG hprog hscore hu' hsize φ hφ
  have hsum := program_sum hprog hG he hC hscore hsize
    (by rintro _ ⟨ψ,hψ,rfl⟩; exact padWord_bounded e P (hs _ hψ))
    (fun n => padWord e P (φ n)) (fun n => Set.mem_image_of_mem _ (hφ n))
  refine (Finset.sum_le_sum (fun n _ => markedSignSum_pad e (Q.T P) hP n (φ n))).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hsum.trans (add_le_add
    (mul_le_mul_of_nonneg_right hu' hδ.le) htx)) (by positivity : (0:ℝ) ≤ 2^dK)).trans_eq ?_
  unfold δ
  field_simp
  ring

def HarmonicSigns (K : Type) [Field K] [NumberField K] (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ e : Coordinates K, LocalUniformity e →
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
      ∀ Q : BallSupply K, Metric.ball (1 : mixedEmbedding.mixedSpace K) Q.r ⊆ G →
        ∀ k B, 0 < B → HarmonicRows e Q (pulledTests e W) k B

theorem HarmonicSigns.finite (h : HarmonicSigns K W) (hw : BoundedWaves W)
    (hl : ∀ e : Coordinates K, ∃ A : BallSupply K, A.WaveCells e (pulledTests e W)) :
    FiniteWeightedSigns K W := by
  intro e hu
  obtain ⟨G,hG,hg⟩ := h e hu
  obtain ⟨A,ha⟩ := hl e
  have hd := maximalTestDecay_of_sparse
    (sparse_of_separated (A.sparse_of_cells e (A.levels_of_waves e ha)))
  exact ⟨G,hG,fun Q hQ k B hb => (hg Q hQ k B hb).centre hb hd (hw.pulled e k)⟩

theorem both_of_harmonic_rows
    (hi : ∀ s : ℕ, ∃ t ≥ s, IntervalInverse W t)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (hl : Hypothesis K → ∀ e : Coordinates K, ∃ A : BallSupply K,
      A.WaveCells e (pulledTests e W))
    (hf : Hypothesis K → PrefixRecovery K)
    (ht : Hypothesis K → HarmonicSigns K (unitWaves W)) : Theorem12 K ∧ Theorem11 K := by
  have hw (h : Hypothesis K) (e : Coordinates K) :
      ∃ A : BallSupply K, A.WaveCells e (pulledTests e (unitWaves W)) := by
    obtain ⟨A,hA⟩ := hl h e
    exact ⟨A,unitWaves_cells hA⟩
  exact both_of_waves_and_prefix (W := unitWaves W)
    (fun r hr => unitWaves_inverse (inverse_of_cofinal hi r hr)) hm hv hw hf
    (fun h => ((ht h).finite unitWaves_bounded (hw h)).weighted unitWaves_bounded)

end SarnakK.Hecke
