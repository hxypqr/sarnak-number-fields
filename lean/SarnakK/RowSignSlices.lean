module

public import SarnakK.SignBridgeFrame
public import SarnakK.RowSignMonotone
public import SarnakK.SignBridgeReal

/-!
# Arithmetic frames from three annuli and the common word lists
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {h g N H k : ℕ} {L Y B M A ε : ℝ} {Ω T P Q : Finset (𝓞 K)}
    {S : Set (𝓞 K → ℂ)} {U : Fin 4 → Set (Space Ω)}

def activePair (K : Type) [Field K] [NumberField K] (L Y : ℝ) (h H : ℕ) :=
  annulus K (4*L) (h*Y) ∪ annulus K (4*L) (H*Y)

structure GoodSlices (e : Coordinates K) (T : Finset (𝓞 K)) (L Y A : ℝ) : Prop where
  large : 1 < L
  positive : 0 < Y
  price : ∀ h : ℕ, 0 < h → volume T (annulus K (4*L) (h*Y)) ≤ A
  sites : ∀ h : ℕ, 0 < h → ∀ y : GridSet K L Y, ∀ v : ↥(cube e h),
    (h : 𝓞 K)*y.val + v.val ∈ annulus K (4*L) (h*Y)

variable (G : GoodSlices e T L Y A)
include G

theorem GoodSlices.family (hh : 0 < h) (hH : 0 < H) (hM : 3*A ≤ M)
    (hΩ : activePair K L Y h H ⊆ Ω) :
    WindowFamily e S Ω T (activePair K L Y h H) k h H L Y M := by
  have h₁ : annulus K (4*L) (h*Y) ⊆ activePair K L Y h H := Finset.subset_union_left
  have h₂ : annulus K (4*L) (H*Y) ⊆ activePair K L Y h H := Finset.subset_union_right
  exact ⟨hΩ,(volume_three Finset.subset_union_left (G.price _ hh) (G.price _ hH)
      (G.price _ hh)).trans hM,
    (cells_inside (G.sites h hh)).trans h₁,
    mesh_support (fun y x => h₁ (G.sites h hh y x)),
    mesh_support (fun y x => h₂ (G.sites H hH y x)),h₂⟩

theorem GoodSlices.fits (hr : RealWords S) (hh : 0 < h) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hw : hull P (annulus K (4*L) (h*Y)) ⊆ Ω) :
    ∀ X ∈ cutMesh e S k L Y h, Fits Ω P X := by
  have hY := G.positive
  have hL := G.large
  exact mesh_fits (cut_real hr k h e) (zero_outside (by positivity) (by positivity))
    (mesh_support (G.sites h hh)) hw hp

set_option maxHeartbeats 1800000 in
theorem GoodSlices.frame (hr : RealWords S) (hh : 0 < h) (hH : 0 < H)
    (hg : 0 < g) (hN : 0 < N) (hM : 3*A ≤ M)
    (hl : Layers Ω P Q T (activePair K L Y h H)
      (activePair K L Y h H ∪ annulus K (4*L) (g*Y)))
    (hw : hull P (annulus K (4*L) (h*Y)) ⊆ Ω)
    (hu : hull P (annulus K (4*L) (N*Y)) ⊆ Ω)
    (hv : hull Q (annulus K (4*L) (N*Y)) ⊆ Ω)
    (hm : RemovalAtoms Ω T (cutMesh e S k L Y g) B ε)
    (h₁ : GramAtoms Ω T P (cutMesh e S k L Y h) B B U)
    (h₂ : GramAtoms Ω T Q (cutMesh e S k L Y h) B B U)
    (h₃ : GramAtoms Ω T P (cutMesh e S k L Y H) B B U) :
    Nonempty (Frame e S Ω T P Q (activePair K L Y h H) k h g N H L Y B M ε U) :=
  ⟨⟨_,hl,(volume_three (Finset.Subset.refl _) (G.price _ hh) (G.price _ hH)
    (G.price _ hg)).trans hM,G.fits hr hh hl.p hw,G.fits hr hN hl.p hu,G.fits hr hN hl.q hv,
    mesh_support (fun y x => Finset.mem_union_right _ (G.sites g hg y x)),hm,h₁,h₂,h₃⟩⟩

end SarnakK.WeightedDescent.Harmonic
