module

public import SarnakK.SignBridgeDyadic
public import SarnakK.SignBridgePlaced

/-!
# A weighted endpoint with the four-family selection proved

The supplied row models now range over actual dyadic prime bands.
The list of words needs a polynomial covering bound, and the shared
placement needs a fixed upper bound on its normalized volume.
There is no separate Gram hypothesis.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology OrdinaryLaw PrimeTransfer PrimeClasses WeightedDescent
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}
local notation "Test" => (𝓞 K → ℂ)

def ArithmeticRows (e : Coordinates K) (Q : BallSupply K) (tests : ℕ → Set Test)
    (k : ℕ) (B : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (j d : ℕ) (L c C M : ℝ) (U : BallSupply K) (H : ℕ → ℕ),
    1 < L ∧ 0 < c ∧ 0 < C ∧ 0 < M ∧ Tendsto H atTop atTop ∧
    ∀ D : ℕ, 1 < D → ∀ᶠ P : ℕ in atTop,
    ∃ ℓ ≤ bandIndex P, ∃ u : Fin 4 → ℕ, (∀ a, u a = 0 ∨ u a = ℓ) ∧
    ∃ Z : GramBoxes e P d,
    ∀ V : ∀ a, AuxiliaryBands ↥(candidateRange D P) (2^Z.m a) (Q.T P),
    (∀ a i, (V a).P i = U.T (2^(i.val - u a))) →
    ∀ᶠ X : ℝ in atTop,
      let A := region e (Metric.closedBall 0 (B * P)) X
      ∀ z ∈ A.image (reduceMod K (paddedSide P)),
      let I := alignedClass (paddedSide P) A z
      let J := cube e (paddedSide P)
      PlacedRows Z V X M
        (fun t : ↥I × ↥J => markAt (Q.T P) (t.1.val + t.2.val))
        (fun t => weight .liouville (t.1.val + t.2.val))
        ((fun φ : Test => fun x : ↥J => φ x.val) '' (padWord e P '' tests k))
        δ m ε C (LongScore e (tests j) (Q.T P) P (H P) (P*X) L c ε)

set_option maxHeartbeats 2000000 in
theorem ArithmeticRows.dyadic {e : Coordinates K} {Q : BallSupply K}
    {tests : ℕ → Set Test} {k : ℕ} {B : ℝ} (h : ArithmeticRows e Q tests k B) :
    DyadicGramAlignment e Q tests k B := by
  intro δ hδ m ε hε
  obtain ⟨j,d,L,c,C,M,U,H,hL,hc,hC,hM,hH,hrows⟩ := h δ hδ m ε hε
  obtain ⟨F,hF,hmean⟩ := markAt_mean_larger e Q
  obtain ⟨D,hD,hGram⟩ := Q.four_gram U e d hM (zero_lt_one.trans_le hF)
    (div_pos (half_pos hε) hC)
  refine ⟨j,L,c,H,hL,hc,hH,?_⟩
  filter_upwards [hmean,hGram,hrows D hD,eventually_gt_atTop (0:ℕ)] with P hP hg hr hp
  obtain ⟨ℓ,hℓ,u,hu,Z,hz⟩ := hr
  obtain ⟨V,hV,hg'⟩ := hg ℓ hℓ u hu Z
  filter_upwards [hg',hz V hV] with X hx hw A z hza
  have hn : (alignedClass (paddedSide P) A z).Nonempty := by
    obtain ⟨n,h₁,h₂⟩ := Finset.mem_image.mp hza
    exact ⟨n,Finset.mem_filter.mpr ⟨h₁,h₂⟩⟩
  let _ := hn.to_subtype
  let _ : Nonempty ↥(cube e (paddedSide P)) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,card_cube]
    exact pow_pos (hp.trans_le (paddedSide_ge P)) _)
  have ht := hw z hza
  dsimp only at ht
  exact ht.gramSteps hC (fun _ => markAt_nonneg _ _) (fun _ => abs_weight_le_one _ _)
    (fun i => hP _ (paddedSide_ge P) i.val) hx

def ArithmeticSigns (K : Type) [Field K] [NumberField K] (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ e : Coordinates K, LocalUniformity e →
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
      ∀ Q : BallSupply K, Metric.ball (1 : mixedEmbedding.mixedSpace K) Q.r ⊆ G →
        ∀ k B, 0 < B → ArithmeticRows e Q (pulledTests e W) k B

theorem ArithmeticSigns.dyadic (h : ArithmeticSigns K W) : DyadicGramSigns K W := by
  intro e hu
  obtain ⟨G,hG,hg⟩ := h e hu
  exact ⟨G,hG,fun Q hQ k B hb => (hg Q hQ k B hb).dyadic⟩

theorem both_of_arithmetic_rows
    (hi : ∀ s : ℕ, ∃ t ≥ s, IntervalInverse W t)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (hl : Hypothesis K → ∀ e : Coordinates K, ∃ A : BallSupply K,
      A.WaveCells e (pulledTests e W))
    (hf : Hypothesis K → PrefixRecovery K)
    (ht : Hypothesis K → ArithmeticSigns K (unitWaves W)) : Theorem12 K ∧ Theorem11 K := by
  have hw (h : Hypothesis K) (e : Coordinates K) :
      ∃ A : BallSupply K, A.WaveCells e (pulledTests e (unitWaves W)) := by
    obtain ⟨A,hA⟩ := hl h e
    exact ⟨A,unitWaves_cells hA⟩
  exact both_of_waves_and_prefix (W := unitWaves W)
    (fun r hr => unitWaves_inverse (inverse_of_cofinal hi r hr)) hm hv hw hf
    (fun h => ((ht h).dyadic.finite unitWaves_bounded (hw h)).weighted unitWaves_bounded)

end SarnakK.Hecke
