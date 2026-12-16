module

public import SarnakK.PlaneKGood
public import SarnakK.SignBridgeGraphRich
public import SarnakK.SignBridgeFlatMain
public import SarnakK.WalkGraph

/-!
# From a dense subgraph to many different windows

Record the index of the first window and both labels. Target uniqueness
makes this code injective even when the subgraph is directed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

open SimLift MarkGraph Flatten

variable {Z P : Finset (𝓞 K)} {E G : Arcs Z P} {F : ↥Z → 𝓞 K → ℂ}
    {Q N h : ℕ} {L X H B C θ : ℝ}
    {ι : Type} {I : ι → Set (𝓞 K)} {e : Coordinates K}
    {x : ι → 𝓞 K} {g : ι → 𝓞 K → ℂ} {D M R : ℕ}

theorem left_count (hr : Rich Z P E F h Q N L X B C θ) (hs : G ⊆ E)
    {idx : ↥Z → ι} (hi : Function.Injective idx) :
    G.card ≤ (G.image (fun a => idx a.1.1)).card * P.card^2 := by
  rw [sq,← Finset.card_product,← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun a => (idx a.1.1,a.1.2.val,a.2.2.val)) ?_ ?_
  · intro a ha
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem (fun a => idx a.1.1) ha,
      Finset.mem_product.mpr ⟨a.1.2.property,a.2.2.property⟩⟩
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  have hac : a = c := Prod.ext (hi (congrArg Prod.fst he))
    (Subtype.ext (congrArg (fun z => z.2.1) he))
  subst c
  exact Prod.ext rfl (hr.unique a b d (hr.activeEdges (hs hab)) (hr.activeEdges (hs hcd))
    (congrArg (fun z => z.2.2) he))

theorem good_of_edges (hr : Rich Z P E F h Q N L X B C θ) (hs : G ⊆ E)
    {idx : ↥Z → ι} (hi : Function.Injective idx) (hp : 0 < P.card) (hh : 0 ≤ H)
    (hm : (X^dK/(D:ℝ)^M) * (P.card:ℝ)^2 ≤ (G.card:ℝ)*H^dK)
    {W : J → ℝ} (hw : ∀ j, |W j| ≤ X^R)
    (he : Ends G fun z => PhaseApprox e (x (idx z)) (I (idx z)) (g (idx z)) H (D^M) W) :
    GoodVertices e x I g X H D M R := by
  let S := G.image (fun a => idx a.1.1)
  refine ⟨S,?_,W,hw,?_⟩
  · apply le_of_mul_le_mul_right _ (show 0 < (P.card:ℝ)^2 by positivity)
    have hle : (G.card:ℝ) ≤ (S.card:ℝ) * (P.card:ℝ)^2 := by
      exact_mod_cast left_count hr hs hi
    exact hm.trans ((mul_le_mul_of_nonneg_right hle (pow_nonneg hh _)).trans_eq (by ring))
  intro i hi'
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi'
  exact (he a ha).1

end SarnakK.PrimeTransfer.ArchPeriod
