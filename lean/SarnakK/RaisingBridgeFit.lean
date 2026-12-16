module

public import SarnakK.RaisingBridgeComparisons
public import SarnakK.RaisingBridgeWitness

/-!
# From an upper dictionary approximation to a wave sample

All comparisons with the lower test are consequences of the sparse
decoder and the finite experiment. The remaining approximation of
the projected average is only a single upper dictionary problem.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information Real
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {X V : Type} [Fintype X] [Fintype V]
    {P : Finset (𝓞 K)} {R L : ↥P → Type} [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]
    (F : LabelData X R L) {s δ : ℝ} (G : HarmonicGrid K V F.p s δ)
    {H : ℝ} (W : RowWords V R L H) (D : 𝓞 K → ℂ)

variable {Y U : Set (𝓞 K → ℂ)} {M e : ℝ} (S : AtomWindow Y M)
    {O : Type} (o : X → O)

structure GridFit (e : ℝ) where
  C : 𝓞 K → ℂ
  output : WaveCost Y H C
  cover : G.covers C
  observed : ∀ x y, o x = o y → G.read C x = G.read C y
  approximation : harmonicMoment S.sites
    (C - ∑ p ∈ P, primeWeight P p • W.project F G o p) ≤ e^2

variable {F G W D S o} [Nonempty V]
    {T : OverlapBounds (PairIndex X R L)} {I J : ℝ}
    {hJ : ∑ d, F.w d * residueKL F.p (F.b d) o (F.u d) ≤ J}

set_option maxHeartbeats 1000000 in
theorem RowRealization.waveSample (h : RowRealization F G W D)
    {A C B a r z g : ℝ} {D₀ : 𝓞 K → ℂ}
    (hP : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hu : F.u = uniformResidue R) (hc : BlockCounts W.q A C)
    (hL : ∀ i, T.L i = overlapAt (blockOverlap W.q) i)
    (hS : ∀ x v, G.site x v ∈ S.sites)
    (hH : 0 ≤ H) (hH' : H ≤ B) (hB : ∀ d : ↥P, OrdinaryLaw.mass d.val * H ≤ B)
    (hd : WaveCost U a D) (hr : ∀ x, ‖D x - D₀ x‖ ≤ r) (hr' : (r * M)^2 ≤ e^2)
    (hb : PairBounds (sampledExperiment F o T I J hJ))
    (hg₁ : s * (H^2 * C) ≤ g) (hg₂ : s * H^2 ≤ g)
    (hz : 2 * (δ * s * B^2) + 2 / (P.card : ℝ) * (H * M)^2 ≤ z)
    (hs : z + g * (sampledExperiment F o T I J hJ).singleLoss ≤ e)
    (hp : z + g * (sampledExperiment F o T I J hJ).pairLoss ≤ e)
    (Y' : GridFit F G W S o e) :
    Nonempty (WaveSample (sampledExperiment F o T I J hJ) P U S D₀ a H e) := by
  have hz' : 2 * (δ * s * B^2) ≤ z := le_trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))) hz
  have hsup := S.sup Y'.output
  have hc' (x : X) (v : V) : ‖G.read Y'.C x v‖ ≤ H := hsup _
  obtain ⟨f,hf,hpair⟩ := W.pair_sample F o T I J hJ hL G.scale hg₂
    (h.compare_distinct o hu hH' hB)
  exact ⟨⟨D,Y'.C,W.project F G o,r,g,z,hd,Y'.output,hr,hr',
    W.project_bound F G o hH hu,W.project_supported F G o hS,Y'.approximation,
    hb,(mul_nonneg G.scale (sq_nonneg _)).trans hg₂,hs,hp,
    W.first_sample F o T I J hJ hc _ Y'.observed hc' G.scale hg₁
      ((h.compare_first o hu hH' hB Y'.C Y'.cover hsup).trans hz'),
    W.mark_sample F o T I J hJ hc hu _ Y'.observed hc' G.scale hg₁
      ((h.compare_mark hP hH' hB Y'.C Y'.cover hsup).trans hz'),
    ⟨f,hf,(add_le_add hpair le_rfl).trans hz⟩⟩⟩

end SarnakK.PrimeTransfer
