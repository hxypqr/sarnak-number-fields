module

public import SarnakK.HeckeBridgeDictionary
public import SarnakK.RaisingBridgeNesting
public import SarnakK.RaisingBridgeTableCost

/-!
# Independent signed names form a single book for prime removal

A grid can be read using any address set at the same side length.
At addresses absent from the original grid the local word is zero.
Thus widening the set of tested starts does not enlarge the net.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Hecke
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {h k : ℕ}
    {L Y C δ L' ρ : ℝ} {U : Set (↥(cube e h) → ℂ)}
    (G : AnnulusGrid e L Y h C δ)

theorem AnnulusGrid.words_neg : ∀ F ∈ G.words U, -F ∈ G.words U := by
  rintro _ ⟨b,hb,rfl⟩
  refine ⟨(fun y => -(b y)),fun y => (hb y).neg,?_⟩
  funext n
  simp only [HarmonicGrid.write,Pi.neg_apply]
  split <;> simp

theorem AnnulusGrid.words_read {F : 𝓞 K → ℂ} (hF : F ∈ G.words U) (y : 𝓞 K) :
    SignedAtom U (fun v : ↥(cube e h) => F ((h : 𝓞 K)*y + v.val)) := by
  obtain ⟨b,hb,rfl⟩ := hF
  by_cases hy : y ∈ annulus K (2*L) Y
  · change SignedAtom U (G.toGrid.read (G.toGrid.write b) ⟨y,hy⟩)
    rw [G.toGrid.read_write]
    exact hb _
  left
  funext v
  by_contra hv
  obtain ⟨x,u,he⟩ := G.toGrid.write_covered b ((h : 𝓞 K)*y + v.val) hv
  let S : Finset (𝓞 K) := {x.val,y}
  let i : ↥S := ⟨x.val,by simp [S]⟩
  let j : ↥S := ⟨y,by simp [S]⟩
  have hp : (i,u) = (j,v) := cube_tiling_inj e G.side S he
  have hxy : x.val = y := congrArg (fun p : ↥S × ↥(cube e h) => p.1.val) hp
  exact hy (hxy ▸ x.property)

theorem AnnulusGrid.book_of_signedCover {T : Type} [Fintype T] (N : SignedCover U T ρ)
    (hT : Fintype.card T ≤ h^k) (hu : ∀ f ∈ U, ∀ v, ‖f v‖ ≤ 1)
    (hs : ∀ y v, G.toGrid.site y v ∈ annulus K L' (h*Y)) :
    GridBook e L' Y h k ρ (G.words U) := by
  have hT' : Nonempty T := ⟨(N.cover 0 (Or.inl rfl)).choose⟩
  refine ⟨⟨_,fun _ => 0,fun _ => Or.inl rfl,rfl⟩,?_,G.toGrid.atom_unit hu,
    T,‹Fintype T›,hT',hT,N.word,fun t v => (N.cost t).unit_bound hu v,?_⟩
  · rintro _ ⟨b,_,rfl⟩
    exact G.toGrid.write_supported hs b
  intro F hF y
  obtain ⟨j,hj⟩ := N.cover _ (G.words_read hF y.val)
  refine ⟨j,?_⟩
  intro v
  rw [norm_sub_rev]
  exact hj v

end SarnakK.PrimeTransfer
