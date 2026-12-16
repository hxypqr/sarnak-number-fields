module

public import SarnakK.RaisingBridgeGridWindow
public import SarnakK.HeckeBridgeAnnulus

/-!
# Enlarging a block dictionary

A refinement adding complete blocks preserves every old atom by
putting zero on the new blocks. This works for independent choices
of words in different blocks, without a new convex combination.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


section
variable {X X' V : Type} [Fintype V] {p : X → ℝ} {q : X' → ℝ}
    {s t δ δ' : ℝ} (G : HarmonicGrid K V p s δ) (G' : HarmonicGrid K V q t δ')

theorem HarmonicGrid.write_read {A : 𝓞 K → ℂ} (hA : G.covers A) :
    G.write (G.read A) = A := by
  funext n
  by_cases h : ∃ i : X × V, G.site i.1 i.2 = n
  · rw [HarmonicGrid.write,dite_eq_left h,HarmonicGrid.read,h.choose_spec]
  rw [HarmonicGrid.write,dite_eq_right h]
  by_contra h'
  obtain ⟨x,v,hx⟩ := hA n (Ne.symm h')
  exact h ⟨(x,v),hx⟩

theorem HarmonicGrid.atoms_embed (i : X → X') (hi : ∀ x v, G'.site (i x) v = G.site x v)
    {U U' : Set (V → ℂ)} (hu : U ⊆ U') :
    G.atoms (fun _ => U) ⊆ G'.atoms (fun _ => U') := by
  rintro _ ⟨b,hb,rfl⟩
  refine ⟨G'.read (G.write b),?_,G'.write_read ?_⟩
  · intro y
    by_cases h : ∃ x, i x = y
    · obtain ⟨x,rfl⟩ := h
      have he : G'.read (G.write b) (i x) = b x := by
        funext v
        rw [HarmonicGrid.read,hi]
        exact congrFun (congrFun (G.read_write b) x) v
      rw [he]
      exact (hb x).imp_right (Or.imp (fun h => hu h) (fun h => hu h))
    left
    funext v
    by_contra hv
    obtain ⟨x,u,hx⟩ := G.write_covered b (G'.site y v) hv
    have hj : (i x,u) = (y,v) := G'.inj ((hi x u).trans hx)
    exact h ⟨x,congrArg Prod.fst hj⟩
  intro n hn
  obtain ⟨x,v,rfl⟩ := G.write_covered b n hn
  exact ⟨i x,v,hi x v⟩

end

theorem annulus_widen {L L' Y : ℝ} (hL : 0 < L) (h : L ≤ L') (hY : 0 ≤ Y) :
    annulus K L Y ⊆ annulus K L' Y := by
  intro n hn
  refine mem_annulus.mpr fun φ => ?_
  have hx := mem_annulus.mp hn φ
  exact ⟨(div_le_div_of_nonneg_left hY hL h).trans hx.1,
    hx.2.trans (mul_le_mul_of_nonneg_right h hY)⟩

variable {e : Coordinates K} {L L' Y C C' δ δ' : ℝ} {h : ℕ}
    (G : AnnulusGrid e L Y h C δ) (G' : AnnulusGrid e L' Y h C' δ')

abbrev AnnulusGrid.words (U : Set (↥(cube e h) → ℂ)) :=
  G.toGrid.atoms (fun _ => U)

theorem AnnulusGrid.words_mono (hL : 0 < L) (hl : L ≤ L')
    {U U' : Set (↥(cube e h) → ℂ)} (hu : U ⊆ U') :
    G.words U ⊆ G'.words U' := by
  have hsub : annulus K (2*L) Y ⊆ annulus K (2*L') Y :=
    annulus_widen (by positivity) (by linarith) G.large.le
  exact G.toGrid.atoms_embed G'.toGrid (fun j => ⟨j.val,hsub j.property⟩) (fun _ _ => rfl) hu

end SarnakK.PrimeTransfer
