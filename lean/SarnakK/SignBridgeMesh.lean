module

public import SarnakK.SignBridgeScale
public import SarnakK.SignBridgeTube
public import SarnakK.SignBridgeWrite
public import SarnakK.RaisingBridgeMeshWords

/-!
# Writing the actual annular mesh in the harmonic dictionary

Every occupied aligned start is a multiple of the side. At the
other starts the word is zero. The normalization depends only on
the grid bound and the radius, uniformly in the selected words.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {h : ℕ} {L Y C δ ρ : ℝ} {U : Set (↥(cube e h) → ℂ)}
    {A : Finset (𝓞 K)} {X : 𝓞 K → ℂ}

def gridBases (A : Finset (𝓞 K)) (h : ℕ) (L Y : ℝ) : Prop :=
  ∀ y : GridSet K L Y, (h : 𝓞 K) * y.val ∈ A

theorem grid_base_aligned (ha : gridBases A h L Y) (y : GridSet K L Y) :
    (h : 𝓞 K) * y.val ∈ alignedClass h A 0 :=
  Finset.mem_filter.mpr ⟨ha y,Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))⟩

theorem site_start (G : AnnulusGrid e L Y h C δ)
    (ha : gridBases A h L Y) (hX : X ∈ meshWords e L Y h U)
    {n : 𝓞 K} (hn : n ∈ alignedClass h A 0) (v : ↥(cube e h))
    (hv : X (n+v.val) ≠ 0) :
    ∃ y : GridSet K L Y, (h : 𝓞 K)*y.val = n := by
  obtain ⟨y,x,hx⟩ := hX.1 _ hv
  let j : ↥(alignedClass h A 0) := ⟨_,grid_base_aligned ha y⟩
  have he : (j,x) = (⟨n,hn⟩,v) := alignedClass_embedding e h A G.side 0 hx
  exact ⟨y,congrArg (fun i : ↥(alignedClass h A 0) × ↥(cube e h) => i.1.val) he⟩

def meshRead (e : Coordinates K) (h : ℕ) (s : ℝ) (X : 𝓞 K → ℂ)
    (n : 𝓞 K) (v : ↥(cube e h)) := amplitude s (n+v.val) * (X (n+v.val)).re

theorem mesh_written (G : AnnulusGrid e L Y h C δ)
    (ha : gridBases A h L Y) (hX : X ∈ meshWords e L Y h U) :
    Written e h A 0 (scale K C (h*Y)) X (meshRead e h (scale K C (h*Y)) X) := by
  constructor
  · intro n hn
    obtain ⟨y,x,hx⟩ := hX.1 n hn
    exact ⟨_,grid_base_aligned ha y,x.val,x.property,hx⟩
  intro n _ x
  have hs := (grid_scale G).1.ne'
  rw [meshRead,amplitude,← mul_assoc,mul_div_cancel₀ _ hs]
  ring

theorem mesh_tube (G : AnnulusGrid e L Y h C δ)
    (ha : gridBases A h L Y) (hX : X ∈ meshWords e L Y h U)
    (hρ : 0 ≤ ρ) (hd : δ ≤ ρ^2) (hd' : δ ≤ 1)
    (n : 𝓞 K) (hn : n ∈ alignedClass h A 0) :
    meshRead e h (scale K C (h*Y)) X n ∈ tube U ρ := by
  by_cases hm : ∃ y : GridSet K L Y, (h : 𝓞 K)*y.val = n
  · obtain ⟨y,rfl⟩ := hm
    let s := scale K C (h*Y)
    let z := (h : 𝓞 K)*y.val
    obtain ⟨hs,hb⟩ := grid_scale G
    have ht := amplitude_mem hs (n:=z) (by
      have hu : 0 ≤ (OrdinaryLaw.mass z)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      linarith only [hu,hb y])
    refine ⟨_,hX.2 y.val,fun v => amplitude s (z+v.val),_,ht,?_⟩
    intro v
    obtain ⟨_,hw,hv⟩ := amplitude_close hs hρ hd hd' (hb y) (G.variation y v)
    exact ⟨hw,hv,rfl⟩
  have hz : meshRead e h (scale K C (h*Y)) X n = 0 := by
    funext v
    have ht : X (n+v.val) = 0 := by_contra fun h => hm (site_start G ha hX hn v h)
    simp [meshRead,ht]
  rw [hz]
  exact tube_zero _ hρ

end SarnakK.WeightedDescent.Harmonic
