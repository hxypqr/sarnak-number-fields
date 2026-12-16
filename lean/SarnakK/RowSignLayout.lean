module

public import SarnakK.RowSignRestrict

/-!
# A polynomial Gram list for any four physical word sizes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {P d k : ℕ} {L b C : ℝ}
    {S : Set (𝓞 K → ℂ)}
local notation "dK" => Module.finrank ℚ K

structure TubeNames (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (k P d H : ℕ) where
  J : Type
  [finite : Fintype J]
  [nonempty : Nonempty J]
  words : J → ↥(cube e H) → ℂ
  net : WordNet (tube (cutWords e S k H) (tubeRadius P)) words (wordMesh P)
  count : (Fintype.card J : ℝ) ≤ (P:ℝ)^d

theorem tube_names (model : CutModel e S) (k : ℕ) :
    ∃ d : ℕ, ∀ᶠ P : ℕ in atTop, ∀ H ≤ P^2, Nonempty (TubeNames e S k P d H) := by
  obtain ⟨_,hc⟩ := model.codes
  obtain ⟨d,ht⟩ := tube_list e hc model.affine model.unit k
  refine ⟨d,?_⟩
  filter_upwards [ht] with P hn H hh
  obtain ⟨J,hJ,hJ',w,hw,h⟩ := hn H hh
  exact ⟨⟨J,w,hw,h⟩⟩

variable (model : CutModel e S) (V : Domain K L) (m : Fin 4 → ℕ)
    (hm : ∀ a, P ≤ 2^m a) (Y : ℝ → ℝ) (hy : Tendsto Y atTop atTop)
    (N : ∀ a, TubeNames e S k P d (2^m a))

def cutBoxes (model : CutModel e S) (V : Domain K L) (m : Fin 4 → ℕ)
    (hm : ∀ a, P ≤ 2^m a) (Y : ℝ → ℝ) (hy : Tendsto Y atTop atTop)
    (N : ∀ a, TubeNames e S k P d (2^m a)) : GramBoxes e P d where
  m := m
  side := hm
  A a x := V.A (((2^m a : ℕ):ℝ) * Y x)
  W a x := (((2^m a : ℕ):ℝ) * Y x)^dK
  reg a := V.regular (hy.const_mul_atTop (by positivity))
  S a := tube (cutWords e S k (2^m a)) (tubeRadius P)
  one a := ⟨0,tube_zero _ (by unfold tubeRadius; positivity)⟩
  bounded _ := tube_bound (cutWords_unit model.unit)
  J a := (N a).J
  finite a := (N a).finite
  nonempty a := (N a).nonempty
  D a := (N a).words
  net a := (N a).net
  count a := (N a).count

set_option maxHeartbeats 1800000 in
theorem cut_layouts (hp : 0 < P)
    (hcap : ∀ᶠ R : ℝ in atTop, (scale K C R)^2 * ((V.A R).card + R^dK) ≤ b)
    (hg : ∀ δ : ℝ, 0 < δ → ∀ᶠ y : ℝ in atTop,
      ∀ h : ℕ, 0 < h → AnnulusGrid e L y h C δ) :
    ∀ᶠ X : ℝ in atTop, ∃ Ω₀ : Finset (𝓞 K), ∀ Ω : Finset (𝓞 K), Ω₀ ⊆ Ω →
      ∃ W : Layout (cutBoxes model V m hm Y hy N) X b Ω,
      ∀ a, ∀ A ∈ cutMesh e S k L (Y X) (2^m a), W.contains a A := by
  let δ := min 1 (tubeRadius P ^ 2)
  have hδ : 0 < δ := by unfold δ tubeRadius; positivity
  let f (a : Fin 4) (x : ℝ) := ((2^m a : ℕ):ℝ) * Y x
  have ht (a : Fin 4) : Tendsto (f a) atTop atTop :=
    hy.const_mul_atTop (by positivity)
  have h₁ := eventually_all.mpr fun a => (ht a).eventually hcap
  have h₂ := eventually_all.mpr fun a => V.bases (by positivity : 0 < (2:ℕ)^m a) hy
  filter_upwards [h₁,h₂,hy.eventually (hg δ hδ)] with X hcap' ha hgrid
  let Ω₀ := Finset.univ.biUnion fun a => boxes e (2^m a) (V.A (f a X))
  refine ⟨Ω₀,fun Ω hΩ => ?_⟩
  have hbox (a) : boxes e (2^m a) (V.A (f a X)) ⊆ Ω :=
    fun _ hx => hΩ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hx⟩)
  let W : Layout (cutBoxes model V m hm Y hy N) X b Ω := {
    z := fun _ => 0
    s := fun a => scale K C (f a X)
    scale := hcap'
    sites := fun a => addresses_of_boxes (by positivity) (hbox a) 0 }
  refine ⟨W,fun a => ?_⟩
  exact cut_represented (S := S) (k := k) (hgrid (2^m a) (by positivity)) (ha a)
    (by unfold tubeRadius; positivity : 0 ≤ tubeRadius P) (min_le_right _ _) (min_le_left _ _)

end SarnakK.WeightedDescent.Harmonic
