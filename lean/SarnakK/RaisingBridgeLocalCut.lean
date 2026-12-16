module

public import SarnakK.RaisingBridgeSlideSelect

/-!
# Moving the support of a local cut word into ambient coordinates

The extra coordinate inequalities encode the window itself. The
correlation is unchanged when written over the common outer annulus.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


structure LocalCut (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (k H : ℕ)
    (z : 𝓞 K) (F : 𝓞 K → ℂ) : Prop where
  word : CutWord S k F
  support : ∀ n, F n ≠ 0 → n-z ∈ cube e H

def SpacedBound (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (k : ℕ)
    (f : 𝓞 K → ℂ) (L X : ℝ) (H c : ℕ) (δ : ℝ) : Prop :=
  ∀ Z ⊆ annulus K L X, SeparatedCentres Z (c*H) →
    ∀ F : ↥Z → 𝓞 K → ℂ, (∀ z, LocalCut e S k H z.val (F z)) →
      (∑ z : ↥Z, ‖∑ n ∈ annulus K (2*L) X, f n * F z n‖) ≤ δ * X^dK

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {k H c : ℕ}
    {z : 𝓞 K} {F f : 𝓞 K → ℂ} {L X ε : ℝ}

theorem LocalCut.unit (h : LocalCut e S k H z F)
    (hu : ∀ g ∈ S, ∀ x, ‖g x‖ ≤ 1) (x : 𝓞 K) : ‖F x‖ ≤ 1 := by
  obtain ⟨g,hg,q,hq⟩ := h.word
  rw [hq]
  split
  · exact hu g hg x
  simp

theorem LocalCut.vanish (h : LocalCut e S k H z F)
    (hgeom : ∀ v ∈ cube e H, z+v ∈ annulus K (2*L) X) :
    ∀ n ∉ annulus K (2*L) X, F n = 0 := by
  intro n hn
  by_contra he
  apply hn
  simpa only [add_sub_cancel] using hgeom _ (h.support n he)

theorem localCut_of_word (hs : AffineStable S) (z : 𝓞 K)
    {w : ↥(cube e H) → ℂ} (hw : w ∈ cutWords e S k H) :
    ∃ g, LocalCut e S (k+2*dK) H z g ∧ ∀ v : ↥(cube e H), g (z+v.val) = w v := by
  obtain ⟨f,hf,hw⟩ := hw
  have ht := ((hf.precompose hs 1 (-z)).neg hs).clip_cube e H (-z)
  refine ⟨_,⟨ht,?_⟩,?_⟩
  · intro n hn
    rw [sub_eq_neg_add]
    by_contra hh
    exact hn (ite_eq_right hh)
  intro v
  simp [v.property,hw]

theorem LocalCut.sum_eq (h : LocalCut e S k H z F)
    (hgeom : ∀ v ∈ cube e H, z+v ∈ annulus K (2*L) X)
    (f : 𝓞 K → ℂ) :
    (∑ n ∈ annulus K (2*L) X, f n * F n) =
      ∑ v : ↥(cube e H), f (z+v.val) * F (z+v.val) := by
  have ht : (cube e H).image (z+·) ⊆ annulus K (2*L) X := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
    exact hgeom v hv
  rw [← Finset.sum_subset ht (f := fun n => f n * F n) ?_,
    Finset.sum_image (fun _ _ _ _ he => add_left_cancel he),← Finset.sum_attach]
  · rfl
  intro n _ hn
  have hh : F n = 0 := by
    by_contra he
    exact hn (Finset.mem_image.mpr ⟨_,h.support n he,add_sub_cancel ..⟩)
  rw [hh,mul_zero]

theorem SpacedBound.slide (model : CutModel e S) (hh : 0 < H) (hc : 0 < c)
    (hgeom : ∀ z ∈ annulus K L X, ∀ v ∈ cube e H, z+v ∈ annulus K (2*L) X)
    (h : SpacedBound e S (k+2*dK) f L X H c ((ε/2)/(c:ℝ)^dK)) :
    SlideBound e S k f L X H ε := by
  apply model.slide_of_spaced hh hc
  intro Z hz hsep w hw
  choose G hg he using fun z : ↥Z => localCut_of_word model.affine z.val (hw z)
  refine le_trans (le_of_eq ?_) (h Z hz hsep G hg)
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [(hg z).sum_eq (hgeom _ (hz z.property))]
  simp only [he]

end SarnakK.PrimeTransfer
