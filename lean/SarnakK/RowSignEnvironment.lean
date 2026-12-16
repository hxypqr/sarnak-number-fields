module

public import SarnakK.RowSignSlices
public import SarnakK.RowSignLayers
public import SarnakK.RowSignRemoval
public import SarnakK.RowSignGram

/-!
# All arithmetic data for a clipped sign descent on paired prime levels
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1200000 in
theorem cut_environment (e : Coordinates K) (Q : BallSupply K) {L : ℝ} (hL : 1 < L) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ {M : ℝ}, M₀ ≤ M →
    ∀ {S : Set (𝓞 K → ℂ)}, CutModel e S → RealWords S →
    ∀ (U : BallSupply K) (k : ℕ) {B ε : ℝ}, 0 < B → 0 < ε →
    ∃ d : ℕ, ∃ b : ℝ, 0 < b ∧ ∀ D : ℕ, 1 < D →
    ∀ᶠ P : ℕ in atTop, ∃ Z : GramBoxes e P d,
    ∀ V : ∀ a, AuxiliaryBands ↥(candidateRange D P) (2^Z.m a) (Q.T P),
    (∀ a i, (V a).P i = U.T (2^(i.val - gramShift P a))) →
    ∀ᶠ X : ℝ in atTop, ∃ Ω F : Finset (𝓞 K),
      WindowFamily e S Ω (Q.T P) F k (paddedSide P) (2^bandIndex P*paddedSide P) L
        ((P:ℝ)*X / paddedSide P) M ∧
      ∃ W : Z.Placement (Q.T P) X b ↥Ω,
      ∀ i : ↥(candidateRange D P), ∃ R : DyadicPair D P i.val,
        Nonempty (Frame e S Ω (Q.T P) (U.T (2^i.val)) (U.T (2^(i.val-bandIndex P))) F k
          (paddedSide P) R.small (2^i.val*paddedSide P) (2^bandIndex P*paddedSide P)
          L ((P:ℝ)*X / paddedSide P) B M ε (fun t => W.families V t i)) := by
  obtain ⟨A,hA,hv⟩ := atom_volume e Q hL
  refine ⟨3*A,by positivity,?_⟩
  intro M hM S model hr U k B ε hB hε
  obtain ⟨d,b,hb,hg⟩ := cut_gram model hr Q U k hL
  refine ⟨d,b,hb,?_⟩
  intro D hD
  filter_upwards [eventually_gt_atTop (0:ℕ),hv,hg,dyadic_pair D hD,cut_layers Q U D,
    remove_lower_cut model hr Q D k hL hB hε] with P hp hvol hgram hpair hlay hremove
  let h := paddedSide P
  let H := 2^bandIndex P * h
  have hh : 0 < h := hp.trans_le (paddedSide_ge P)
  have hH : 0 < H := by unfold H; positivity
  let R := fun i : ↥(candidateRange D P) => (hpair i).some
  have hdel := eventually_all.mpr fun i : ↥(candidateRange D P) => hremove i.val (R i)
  obtain ⟨Z,hZ⟩ := hgram
  refine ⟨Z,?_⟩
  intro V hV
  have ht := gram_clock hp
  filter_upwards [hZ D V hV,ht.eventually hvol,ht.eventually hdel,
    ht.eventually (grid_sites_inside e hL),ht.eventually (eventually_gt_atTop 0)]
    with X hX hv' hd hs hy
  let Y := (P:ℝ)*X / paddedSide P
  have G : GoodSlices e (Q.T P) L Y A := ⟨hL,hy,hv',hs⟩
  let F := activePair K L Y h H
  obtain ⟨Ω₁,h₁⟩ := hX
  obtain ⟨Ω₂,h₂⟩ := hlay L Y F
  let Ω := Ω₁ ∪ Ω₂ ∪ F
  have hw₁ : Ω₁ ⊆ Ω := Finset.subset_union_left.trans Finset.subset_union_left
  have hw₂ : Ω₂ ⊆ Ω := Finset.subset_union_right.trans Finset.subset_union_left
  obtain ⟨W,hw⟩ := h₁ Ω hw₁
  refine ⟨Ω,F,G.family hh hH hM Finset.subset_union_right,W,fun i => ⟨R i,?_⟩⟩
  obtain ⟨hl,hbase,hfirst,hsecond,hsmall⟩ := h₂ Ω hw₂ i (R i)
  obtain ⟨h₁',h₂',h₃'⟩ := hw i (le_rfl : B ≤ B)
  exact G.frame hr hh hH (R i).pos (by positivity) hM hl hbase hfirst hsecond
    (hd i Ω hsmall) h₁' h₂' h₃'

end SarnakK.WeightedDescent.Harmonic
