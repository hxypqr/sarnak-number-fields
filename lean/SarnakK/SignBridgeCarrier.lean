module

public import SarnakK.SignBridgePassage
public import SarnakK.SignBridgeEmbed
public import SarnakK.RaisingBridgeMeshWords
public import SarnakK.RaisingBridgeAnnularCover

/-!
# A finite carrier for actual grid words and their dilations

The carrier can be much larger than the active set. Its size does
not enter the estimates, so it can contain all displaced boxes and
all the images and preimages needed by the finite family of bands.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

def boxes (e : Coordinates K) (H : ℕ) (A : Finset (𝓞 K)) : Finset (𝓞 K) :=
  A.biUnion fun n => (cube e H).image (fun v => n+v)

def hull (P V : Finset (𝓞 K)) : Finset (𝓞 K) :=
  V ∪ (P.biUnion fun p => V.image (p * ·)) ∪ preimages P V

variable {Ω P V A : Finset (𝓞 K)} {e : Coordinates K} {H : ℕ}

theorem addresses_of_boxes (hh : 0 < H) (h : boxes e H A ⊆ Ω) (z : ModRing K H) :
    Addresses e H A z Ω :=
  ⟨hh,fun n hn v hv => h (Finset.mem_biUnion.mpr ⟨n,(Finset.mem_filter.mp hn).1,
    Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩)⟩

omit [NumberField K] in
theorem fits_hull {X : 𝓞 K → ℂ} (h : hull P V ⊆ Ω) (hp : ∀ p ∈ P, p ≠ 0)
    (hx : InWindow V X) : Fits Ω P X := by
  have hs : V ⊆ Ω := fun _ hn => h (Finset.mem_union_left _ (Finset.mem_union_left _ hn))
  refine ⟨hx.enlarge hs,?_,?_⟩
  · intro p hi n hn
    have hv : n ∈ V := by_contra fun hz => hn (hx.outside _ hz)
    exact h (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨p,hi,Finset.mem_image.mpr ⟨n,hv,rfl⟩⟩)))
  · intro p hi n hn
    have hv : p*n ∈ V := by_contra fun hz => hn (hx.outside _ hz)
    exact h (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨p,hi,Finset.mem_image.mpr ⟨_,hv,quotient_mul (hp p hi) n⟩⟩))

def RealWords {I : Type} (U : Set (I → ℂ)) : Prop := ∀ f ∈ U, ∀ i, (f i).im = 0

theorem RealWords.signed {I : Type} {U : Set (I → ℂ)} (h : RealWords U)
    {f : I → ℂ} (hf : SignedAtom U f) (i : I) : (f i).im = 0 := by
  rcases hf with rfl|hf|hf
  · rfl
  · exact h f hf i
  simpa using h _ hf i

variable {L Y : ℝ} {U : Set (↥(cube e H) → ℂ)}

theorem mesh_support (h : ∀ y : GridSet K L Y, ∀ x : ↥(cube e H),
    (H : 𝓞 K)*y.val + x.val ∈ V) : Supported (meshWords e L Y H U) V := by
  intro X hX n hn
  by_contra he
  obtain ⟨y,x,rfl⟩ := hX.1 _ he
  exact hn (h y x)

theorem mesh_real (hu : RealWords U) : RealWords (meshWords e L Y H U) := by
  intro X hX n
  by_cases hn : X n = 0
  · simp [hn]
  obtain ⟨y,x,rfl⟩ := hX.1 _ hn
  exact hu.signed (hX.2 y.val) x

theorem zero_outside {L R : ℝ} (hl : 0 < L) (hr : 0 < R) :
    (0 : 𝓞 K) ∉ annulus K L R := by
  intro h
  have he := (mem_annulus.mp h (Classical.arbitrary (K →+* ℂ))).1
  simp only [map_zero,norm_zero] at he
  exact (div_pos hr hl).not_ge he

theorem mesh_fits (hu : RealWords U) (hz : (0:𝓞 K) ∉ V)
    (hs : Supported (meshWords e L Y H U) V) (hw : hull P V ⊆ Ω)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) :
    ∀ X ∈ meshWords e L Y H U, Fits Ω P X :=
  fun X hX => fits_hull hw (fun p h => (prime_sign (hp p h)).1)
    ⟨mesh_real hu X hX,hs X hX _ hz,hs X hX⟩

end SarnakK.WeightedDescent.Harmonic
