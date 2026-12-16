module

public import SarnakK.RaisingBridgeRegionWords

/-!
# Pullback on restricted meshes

A whole coarse dictionary supplies the preimage bound for rounding.
For the actual return map it suffices to cover preimages of the
selected blocks, and each local read still uses the same finite table.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open OrdinaryLaw

variable {e : Coordinates K} {J I : Finset (𝓞 K)} {h n N k : ℕ}
    {L Y C δ ρ : ℝ} {S : Set (𝓞 K → ℂ)} {U : Set (↥(cube e h) → ℂ)}
    (G : RegionGrid e J L Y h C δ ρ) (G' : RegionGrid e I L Y N C δ ρ)

theorem RegionGrid.words_sub :
    G.toGrid.atoms (fun _ => U) ⊆ G.full.words U := by
  rw [G.words_eq,G.full.words_eq]
  rintro X ⟨hs,hw⟩
  refine ⟨?_,hw⟩
  intro x hx
  obtain ⟨j,v,hv⟩ := hs x hx
  exact ⟨meshInclusion G.sub j,v,hv⟩

include G' in
theorem RegionGrid.read_pull {p : 𝓞 K} {M H : ℝ}
    (model : CutModel e S) (hM : 0 ≤ M)
    (ht : ((tiles e (M+1)).card : ℝ) ≤ H)
    (hd : ∀ v : ↥(cube e h), p*v.val ∈ centredBox e (M*N))
    {X : 𝓞 K → ℂ} (hX : X ∈ regionCut e S k I N) (z : 𝓞 K) :
    WaveCost (cutWords e S (k+2*dK) h) H
      (fun v => primePull p X (z+v.val)) := by
  have hX' : X ∈ G'.toGrid.atoms (fun _ => cutWords e S k N) := by
    rw [G'.words_eq]
    exact hX
  obtain ⟨b,hb,rfl⟩ := hX'
  let a := tileMessage e G'.full.side M (fun j : ↥I => j) (p*z)
  let u (v : ↥(cube e h)) := p*v.val
  have hs (j v) : G'.toGrid.site j v = 0 + N • j.val + v.val := by
    rw [zero_add,nsmul_eq_mul]
    rfl
  have he : (fun v : ↥(cube e h) => primePull p (G'.toGrid.write b) (z+v.val)) =
      fun v => tileDecode e G'.full.side b a (u v) := by
    funext v
    have hd' := G'.toGrid.decode_at e G'.full.side 0 hs (fun j => j) b (p*z) (u v) hM (hd v)
    rw [zero_add] at hd'
    refine Eq.trans ?_ hd'.symm
    rw [primePull,mul_add]
  rw [he]
  have hp := pullPieces_cut (k := k) (h := h) e G'.full.side model.affine p M
  have hw := tileDecode_cost e G'.full.side u b zero_le_one zero_le_one
    (fun j => (hb j).cost) a (hp a.1)
  rw [mul_one,mul_one] at hw
  exact hw.increase ht

theorem RegionGrid.pull {p : 𝓞 K} {M H : ℝ}
    (model : CutModel e S) (hM : 0 ≤ M) (hH : 0 < H)
    (ht : ((tiles e (M+1)).card : ℝ) ≤ H)
    (hd : ∀ v : ↥(cube e h), p*v.val ∈ centredBox e (M*N))
    (hcov : ∀ x : 𝓞 K, (∃ j v, G'.toGrid.site j v = p*x) →
      ∃ j v, G.toGrid.site j v = x)
    {X : 𝓞 K → ℂ} (hX : X ∈ regionCut e S k I N) :
    WaveCost (regionCut e S (k+2*dK) J h) H (primePull p X) := by
  have hc : G.toGrid.covers (primePull p X) := by
    intro n hn
    exact hcov n (hX.1 (p*n) (fun he => hn (by simp [primePull,he])))
  unfold regionCut
  rw [← G.words_eq,← G.toGrid.write_read hc]
  exact G.toGrid.patch (U := fun _ => cutWords e S (k+2*dK) h)
    (Set.Subset.refl _) hH _ (fun j => G'.read_pull model hM ht hd hX ((h:𝓞 K)*j.val))

end SarnakK.PrimeTransfer
