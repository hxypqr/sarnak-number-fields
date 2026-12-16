module

public import SarnakK.RaisingBridgeRegion
public import SarnakK.RaisingBridgeCutLift

/-!
# Words on a selected region of a mesh

The global support is the union of the selected blocks. Every block
of the ambient mesh reads a signed local atom, with the zero choice
on the remaining blocks.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


def regionWords (e : Coordinates K) (J : Finset (𝓞 K)) (h : ℕ)
    (U : Set (↥(cube e h) → ℂ)) : Set (𝓞 K → ℂ) :=
  {F | (∀ n, F n ≠ 0 → ∃ y : ↥J, ∃ v : ↥(cube e h),
        (h : 𝓞 K)*y.val + v.val = n) ∧
    ∀ y : 𝓞 K, SignedAtom U (fun v : ↥(cube e h) => F ((h : 𝓞 K)*y + v.val))}

abbrev regionCut (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (k : ℕ)
    (J : Finset (𝓞 K)) (h : ℕ) := regionWords e J h (cutWords e S k h)

variable {e : Coordinates K} {J I : Finset (𝓞 K)} {h k l : ℕ}
    {L Y C δ ρ : ℝ} {S : Set (𝓞 K → ℂ)} {U : Set (↥(cube e h) → ℂ)}

theorem regionCut_mono (hi : J ⊆ I) (hk : k ≤ l) :
    regionCut e S k J h ⊆ regionCut e S l I h := by
  rintro F ⟨hs,hw⟩
  have hu := cutWords_mono (e := e) (h := h) (Set.Subset.refl S) hk
  refine ⟨?_,fun y => (hw y).imp_right (Or.imp (fun h => hu h) (fun h => hu h))⟩
  intro n hn
  obtain ⟨j,v,rfl⟩ := hs n hn
  exact ⟨⟨j.val,hi j.property⟩,v,rfl⟩

theorem regionWords_finite {X : 𝓞 K → ℂ} (hX : X ∈ regionWords e J h U) :
    (Function.support X).Finite := by
  let f (i : ↥J × ↥(cube e h)) := (h : 𝓞 K)*i.1.val + i.2.val
  refine (Set.finite_range f).subset ?_
  intro n hn
  obtain ⟨j,v,hv⟩ := hX.1 n hn
  exact ⟨(j,v),hv⟩

theorem RegionGrid.words_eq (G : RegionGrid e J L Y h C δ ρ) :
    G.toGrid.atoms (fun _ => U) = regionWords e J h U := by
  ext F
  constructor
  · intro hF
    refine ⟨G.toGrid.covers_atoms (WaveCost.atom hF),?_⟩
    intro y
    obtain ⟨b,hb,rfl⟩ := hF
    by_cases hy : y ∈ J
    · change SignedAtom U (G.toGrid.read (G.toGrid.write b) ⟨y,hy⟩)
      rw [G.toGrid.read_write]
      exact hb _
    left
    funext v
    by_contra hv
    obtain ⟨x,u,he⟩ := G.toGrid.write_covered b ((h : 𝓞 K)*y + v.val) hv
    let I : Finset (𝓞 K) := {x.val,y}
    let i : ↥I := ⟨x.val,by simp [I]⟩
    let j : ↥I := ⟨y,by simp [I]⟩
    have hxy : (i,u) = (j,v) := cube_tiling_inj e G.full.side I he
    have he' : x.val = y := congrArg (fun p : ↥I × ↥(cube e h) => p.1.val) hxy
    exact hy (he' ▸ x.property)
  rintro ⟨hs,hw⟩
  exact ⟨G.toGrid.read F,fun j => hw j.val,G.toGrid.write_read hs⟩

theorem region_pull_bottom (hu : ∀ b ∈ U, ∀ v, ‖b v‖ ≤ 1)
    (B : Finset (𝓞 K)) {p : 𝓞 K} (hp : ∀ x : 𝓞 K, ∀ j : ↥J, ∀ v : ↥(cube e h),
      (h : 𝓞 K)*j.val+v.val = p*x → x ∈ B)
    {X : 𝓞 K → ℂ} (hX : X ∈ regionWords e J h U) :
    (∀ n ∉ B, primePull p X n = 0) ∧ (∀ n, ‖primePull p X n‖ ≤ 1) := by
  constructor
  · intro n hn
    rw [primePull,neg_eq_zero]
    by_contra he
    obtain ⟨j,v,hv⟩ := hX.1 (p*n) he
    exact hn (hp n j v hv)
  intro n
  rw [primePull,norm_neg]
  by_cases he : X (p*n) = 0
  · simp [he]
  obtain ⟨j,v,hv⟩ := hX.1 (p*n) he
  rw [← hv]
  exact (hX.2 j.val).unit_bound hu v

end SarnakK.PrimeTransfer
