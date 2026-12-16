module

public import SarnakK.RaisingBridgeFit
public import SarnakK.RaisingBridgePatch
public import SarnakK.RaisingBridgeGridEnergy

/-!
# A single-block approximation suffices for the global fit

Choose the same approximant for equal conditional averages. This is
constant on the observation fibers. Independent finite mixtures then
patch these choices without adding their individual costs.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information Real
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {X V : Type} [Fintype X] [Fintype V]
    {P : Finset (𝓞 K)} {R L : ↥P → Type} [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]
    (F : LabelData X R L) {s δ : ℝ} (G : HarmonicGrid K V F.p s δ)
    {H : ℝ} (W : RowWords V R L H) (D : 𝓞 K → ℂ)

variable {Y U : Set (𝓞 K → ℂ)} {M e : ℝ} (S : AtomWindow Y M)
    {O : Type} (o : X → O)

theorem uniform_choice {I A B : Type} (f : I → A) (R : A → B → Prop)
    (h : ∀ i, ∃ b, R (f i) b) :
    ∃ g : I → B, (∀ i, R (f i) (g i)) ∧ ∀ i j, f i = f j → g i = g j := by
  have hh (a : Set.range f) : ∃ b, R a.val b := by
    obtain ⟨i,hi⟩ := a.property
    rw [← hi]
    exact h i
  choose k hk using hh
  refine ⟨fun i => k ⟨f i,i,rfl⟩, fun i => hk ⟨f i,i,rfl⟩,fun i j h => ?_⟩
  exact congrArg k (Subtype.ext h)

set_option maxHeartbeats 750000 in
theorem gridFit_of_local [Nonempty V] (hw : ∀ d, F.w d = primeWeight P d.val)
    (hS : ∀ x v, G.site x v ∈ S.sites) (hH : 0 < H)
    (B : Set (V → ℂ)) (hY : G.atoms (fun _ => B) ⊆ Y)
    {t : ℝ} (ht : (1+δ) * s * t ≤ e^2)
    (ha : ∀ x, ∃ b, WaveCost B H b ∧
      ∑ v, ‖b v - W.average F o x v‖ ^ 2 ≤ t * Fintype.card V) :
    Nonempty (GridFit F G W S o e) := by
  obtain ⟨b,hb,hcongr⟩ := uniform_choice (W.average F o)
    (fun a c => WaveCost B H c ∧ ∑ v, ‖c v - a v‖ ^ 2 ≤ t * Fintype.card V) ha
  have hfit := G.patch hY hH b (fun x => (hb x).1)
  have hc := G.write_covered b
  refine ⟨⟨G.write b,hfit,hc,?_,?_⟩⟩
  · intro x y h
    rw [G.read_write]
    exact hcongr x y (W.average_congr F o h)
  have hd := G.covers_sum P (primeWeight P) (W.project F G o)
    (fun p hp => W.project_covered F G o ⟨p,hp⟩)
  refine le_trans (G.energy F.hp F.pSum hS (G.covers_sub hc hd) ?_) ht
  intro x
  have hread : G.read (G.write b - ∑ p ∈ P, primeWeight P p • W.project F G o p) =
      G.read (G.write b) - G.read (∑ p ∈ P, primeWeight P p • W.project F G o p) := rfl
  rw [hread,G.read_write,W.read_average F G o hw]
  exact (hb x).2

end SarnakK.PrimeTransfer
