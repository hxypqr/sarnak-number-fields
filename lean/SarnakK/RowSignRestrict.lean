module

public import SarnakK.SignBridgeReal
public import SarnakK.SignBridgeShortCost
public import SarnakK.SignBridgeTubeCut
public import SarnakK.SignBridgeDomain

/-!
# Top-mark removal survives restriction to the active annulus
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

theorem RemovalAtoms.restrict (h : RemovalAtoms Ω' T S B ε)
    (hw : Ω ⊆ Ω') (hi : ∀ X ∈ S, InWindow Ω X) :
    RemovalAtoms Ω T S B ε := by
  obtain ⟨r,hr,he,h⟩ := h
  refine ⟨r,hr,he,?_⟩
  intro X hx Z hz
  have hs := hi Z hz
  have hs' := hs.enlarge hw
  have heq : defect Ω T X Z = defect Ω' T X Z := by
    rw [defect,defect,inner_multiplier,inner_multiplier,(hs.top_mul T).pair,
      (hs'.top_mul T).pair,hs.pair,hs'.pair]
  rw [heq]
  exact h X hx Z hz

theorem cut_represented (G : AnnulusGrid e L Y H C δ)
    (ha : gridBases A H L Y) (hρ : 0 ≤ ρ) (hd : δ ≤ ρ^2) (hd' : δ ≤ 1) :
    Represents e H A 0 (scale K C (H*Y)) (cutMesh e S k L Y H)
      (tube (cutWords e S k H) ρ) := by
  intro X hx
  exact ⟨_,mesh_written G ha hx,mesh_tube G ha hx hρ hd hd'⟩

theorem cut_inWindow (hR : RealWords S)
    (hl : 0 < L) (hr : 0 < (H:ℝ)*Y)
    (hs : ∀ y : GridSet K L Y, ∀ v : ↥(cube e H),
      (H : 𝓞 K)*y.val + v.val ∈ annulus K (4*L) (H*Y))
    (hw : annulus K (4*L) (H*Y) ⊆ Ω) :
    ∀ X ∈ cutMesh e S k L Y H, InWindow Ω X := by
  intro X hx
  have h : ∀ n ∉ annulus K (4*L) (H*Y), X n = 0 := mesh_support hs X hx
  exact ⟨mesh_real (cut_real hR k H e) X hx,h 0 (zero_outside (by positivity) hr),
    fun n hn => h n (mt (@hw n) hn)⟩

end SarnakK.WeightedDescent.Harmonic
