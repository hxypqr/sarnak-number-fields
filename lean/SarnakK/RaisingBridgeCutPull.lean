module

public import SarnakK.RaisingBridgeCutLift

/-!
# The two return maps on clipped meshes

One upper mesh may be factored in different ways. The same cost
works for every factorization, prime in the narrow annulus and
local word. Only the number of allowed linear cuts increases.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open OrdinaryLaw

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

theorem cutMesh_mono {L L' Y : ℝ} {k l h : ℕ} (hL : 0 < L) (hl : L ≤ L')
    (hY : 0 ≤ Y) (hk : k ≤ l) : cutMesh e S k L Y h ⊆ cutMesh e S l L' Y h :=
  meshWords_mono hL hl hY (cutWords_mono (Set.Subset.refl _) hk)

set_option maxHeartbeats 900000 in
theorem CutModel.pull (model : CutModel e S) {L a : ℝ} (hL : 1 < L)
    (ha : 1 < a) (ha₂ : a ≤ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ {h n N k l : ℕ} {L' H : ℝ}, 0 < h → 0 < n → N = n*h →
    k+2*dK ≤ l → a^3*L ≤ L' → c ≤ H →
    ∀ p ∈ annulus K a n, ∀ X ∈ cutMesh e S k L Y N,
      WaveCost (cutMesh e S l L' Y h) H (primePull p X) := by
  obtain ⟨M,hM,hpull⟩ := tight_pull_cost e hL ha ha₂
  obtain ⟨C,_,h₀⟩ := annulus_grid e (width_step hL ha)
  obtain ⟨C',_,h₁⟩ := annulus_grid e hL
  let c := 1 + ((tiles e (M+1)).card : ℝ)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [hpull,h₀ 1 zero_lt_one,h₁ 1 zero_lt_one] with Y hp hg hg'
  intro h n N k l L' H hh hn hN hk hL' hH p hu X hX
  have G := hg h hh
  have G' := hg' N (hN.symm ▸ Nat.mul_pos hn hh)
  have ht : ((tiles e (M+1)).card : ℝ) * 1 ≤ H := by
    rw [mul_one]
    exact (le_add_of_nonneg_left zero_le_one).trans hH
  have hb := hp hN G G' zero_le_one (hc.trans_le hH) ht (cutWords e S (k+2*dK) h)
    (cutWords e S k N) p hu (pullPieces_cut e G'.side model.affine p M)
  rw [G'.words_eq,G.words_eq] at hb
  exact (hb X hX).mono (cutMesh_mono (zero_lt_one.trans (width_step hL ha)) hL' G.large.le hk)

theorem cutMesh_book (model : CutModel e S) {L L' : ℝ} (hL : 1 < L) (hl : 2*L < L')
    (k : ℕ) :
    ∃ r : ℕ, ∀ {δ : ℝ}, 0 < δ → ∃ h₀ : ℕ,
      ∀ᶠ Y : ℝ in atTop, ∀ h : ℕ, h₀ ≤ h → Hecke.GridBook e L' Y h r δ (cutMesh e S k L Y h) := by
  obtain ⟨r,hr⟩ := model.cover k
  obtain ⟨C,_,hgrid⟩ := annulus_grid e hL
  have h₁ : 0 < 2*L := by linarith
  have ha : 1 < L'/(2*L) := (one_lt_div h₁).mpr hl
  refine ⟨r,?_⟩
  intro δ hδ
  obtain ⟨h₀,hh₀⟩ := eventually_atTop.1 ((hr hδ).and (eventually_gt_atTop (0:ℕ)))
  refine ⟨h₀,?_⟩
  filter_upwards [hgrid 1 zero_lt_one,grid_margins e hL ha] with Y hg hm
  intro h hge
  obtain ⟨⟨T,hT,ht,⟨N⟩⟩,hh⟩ := hh₀ h hge
  have G := hg h hh
  have hs := (hm h hh).1
  rw [div_mul_cancel₀ _ h₁.ne'] at hs
  unfold cutMesh
  rw [← G.words_eq]
  exact G.book_of_signedCover N ht (cutWords_unit model.unit) hs

end SarnakK.PrimeTransfer
