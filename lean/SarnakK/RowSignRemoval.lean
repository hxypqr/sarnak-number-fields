module

public import SarnakK.RowSignRestrict
public import SarnakK.RowSignDyadic

/-!
# Uniform deletion of the top mark after either dyadic division
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {H P k : ℕ} {L Y C δ ρ B ε : ℝ} {A T Ω Ω' : Finset (𝓞 K)}
    {S : Set (𝓞 K → ℂ)}
local notation "dK" => Module.finrank ℚ K

set_option maxHeartbeats 2000000 in
theorem remove_cut_mesh (model : CutModel e S) (hr : RealWords S)
    (Q : BallSupply K) (r k : ℕ) (hL : 1 < L) (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ H : ℕ, H ≤ P^2 → (∃ m : ℕ, H = 2^m) →
    P ≤ 2^(r * bandIndex P) * H →
    ∀ᶠ Y : ℝ in atTop, ∀ Ω : Finset (𝓞 K), annulus K (4*L) (H*Y) ⊆ Ω →
      RemovalAtoms Ω (Q.T P) (cutMesh e S k L Y H) B ε := by
  obtain ⟨d,hc⟩ := model.codes
  obtain ⟨g,hnet⟩ := tube_list e hc model.affine model.unit k
  obtain ⟨C,hC,hgrid⟩ := annulus_grid e hL
  obtain ⟨V⟩ := domain_exists e hL
  obtain ⟨M,hM,hcap⟩ := V.cap C hC
  filter_upwards [eventually_gt_atTop (0:ℕ),hnet,remove_smaller e Q r g hM hB he]
    with P hp hn hd H hu heq hh
  obtain ⟨m,rfl⟩ := heq
  let h : ℕ := 2^m
  have h₀ : 0 < h := by unfold h; positivity
  obtain ⟨J,hJ,hJ',D,hD,hsize⟩ := hn h hu
  let δ := min 1 (tubeRadius P ^ 2)
  have hδ : 0 < δ := by unfold δ tubeRadius; positivity
  have ht : Tendsto (fun y : ℝ => h*y) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hm := hd m hh hD (tube_bound (cutWords_unit model.unit)) hsize (V.regular ht)
  filter_upwards [hm,hgrid δ hδ,ht.eventually hcap,V.bases h₀ tendsto_id,
    grid_sites_inside e hL,eventually_gt_atTop 0] with Y hm' hg hcap' ha hs hy Ω hΩ
  have hg' := hg h h₀
  let Ω' := Ω ∪ boxes e h (V.A (h*Y))
  have hj := addresses_of_boxes (Ω := Ω') h₀ Finset.subset_union_right 0
  have hrepr := cut_represented (S := S) (k := k) hg' ha
    (by unfold tubeRadius; positivity : 0 ≤ tubeRadius P) (min_le_right _ _) (min_le_left _ _)
  exact (hm' hj hcap' hB.le le_rfl hrepr).restrict Finset.subset_union_left
    (cut_inWindow hr (zero_lt_one.trans hL) (by positivity) (hs h h₀) hΩ)

theorem remove_lower_cut (model : CutModel e S) (hr : RealWords S)
    (Q : BallSupply K) (D k : ℕ) (hL : 1 < L) (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ i : ℕ, ∀ R : DyadicPair D P i,
      ∀ᶠ Y : ℝ in atTop, ∀ Ω : Finset (𝓞 K), annulus K (4*L) (R.small*Y) ⊆ Ω →
        RemovalAtoms Ω (Q.T P) (cutMesh e S k L Y R.small) B ε := by
  filter_upwards [remove_cut_mesh model hr Q (2*D) k hL hB he] with P hp i R
  have hs : R.small ≤ paddedSide P := R.eq ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have ht := hs.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans R.top)
  exact hp R.small ht R.small_pow R.lower

end SarnakK.WeightedDescent.Harmonic
