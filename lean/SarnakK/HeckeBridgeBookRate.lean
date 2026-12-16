module

public import SarnakK.HeckeBridgeDictionaryRate
public import SarnakK.TowerCover
public import SarnakK.HeckeBridgeMeshIteration

/-!
# Uniform dictionaries for successive mesh widths and increasing cut counts
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

variable {A : BallSupply K} {H : ℕ → BallSupply K} {e : Coordinates K}
    {L : ℝ} {S : Set (𝓞 K → ℂ)}

theorem BallSupply.Dictionary.restrict {A : BallSupply K} {U : Finset (𝓞 K)}
    {J : Finset ℕ} {B B' : Set Test} {η : ℝ} (d : A.Dictionary U J B η)
    (hne : B'.Nonempty) (h : B' ⊆ B) : A.Dictionary U J B' η :=
  ⟨hne,fun X hX => d.out X (h hX),fun X hX => d.unit X (h hX),
    fun i hi j hj hij X hX Y hY => d.disc i hi j hj hij X (h hX) Y (h hY)⟩

theorem cutMesh_nonempty (e : Coordinates K) (S : Set Test) (k : ℕ) (L Y : ℝ) (h : ℕ) :
    (cutMesh e S k L Y h).Nonempty :=
  ⟨0,fun _ hn => (hn rfl).elim,fun _ => Or.inl rfl⟩

set_option maxHeartbeats 1800000 in
theorem BallSupply.ControlledSupply.mesh_rate (hs : BallSupply.ControlledSupply H)
    (hr : ∀ m, (H m).r ≤ A.r) (model : CutModel e S) (hL : 1 < L)
    {η : ℕ → ℝ} (hη : ∀ m, 0 < η m) (hη' : RealTowerBound (fun m => (η m)⁻¹))
    {k : ℕ → ℕ} (hk : TowerBound k) :
    ∃ N : ℕ → ℕ, TowerBound N ∧ ∀ m h n b : ℕ,
      N m ≤ h → N m ≤ n → n ≤ b → (b+1)^4 ≤ h → h^2 ≤ 2^n →
      ∀ Y : ℝ, gridRadius K b ≤ Y → ∀ W : ℝ, 0 < W → W ≤ 3*L →
      (H m).Dictionary (annulus K (2*(4*L)) (h*Y)) (Finset.Ico n b)
        (cutMesh e S (k m) W Y h) (η m) := by
  obtain ⟨r,hr',hcov⟩ := model.cover_rate_strong hk
  obtain ⟨δ,hδ,hd,N,hN,hbook⟩ := hs.dictionary_rate hr e
    (show 1 < 2*(4*L) by linarith) hη hη' hr'
  obtain ⟨T,hT,ht⟩ := hcov hδ hd
  have h₁ : 1 < 3*L := by linarith
  have h₂ : 0 < 2*(3*L) := by linarith
  have ha : 1 < 2*(4*L)/(2*(3*L)) := (one_lt_div h₂).mpr (by linarith)
  obtain ⟨C,_,hgrid⟩ := annulus_grid e h₁
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp ((hgrid 1 zero_lt_one).and (grid_margins e h₁ ha))
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((gridRadius_tendsto K).eventually (eventually_ge_atTop Z))
  refine ⟨_,(hN.maximum hT).maximum (.const R),?_⟩
  intro m h n b hh hn hnb hb hk Y hY W hW hW'
  have hv := ((le_max_left _ _).trans hh)
  have h₃ := ((le_max_left _ _).trans hn)
  have hY' := (hR b (((le_max_right _ _).trans hn).trans hnb)).trans hY
  have hp : 0 < h := lt_of_lt_of_le (by positivity) hb
  obtain ⟨g,hmargin⟩ := hZ _ hY'
  have G := g h hp
  have hsub : cutMesh e S (k m) W Y h ⊆ cutMesh e S (k m) (3*L) Y h :=
    cutMesh_mono hW hW' G.large.le le_rfl
  refine (hbook m h n b ((le_max_left _ _).trans hv) ((le_max_left _ _).trans h₃)
    hnb hb hk Y hY _ ?_).restrict (cutMesh_nonempty _ _ _ _ _ _) hsub
  obtain ⟨J,hJ,hcard,⟨net⟩⟩ := ht m h ((le_max_right _ _).trans hv) h le_rfl
  have hout := (hmargin h hp).1
  rw [div_mul_cancel₀ _ h₂.ne'] at hout
  unfold cutMesh
  rw [← G.words_eq]
  exact G.book_of_signedCover net hcard (cutWords_unit model.unit) hout

end SarnakK.Hecke
