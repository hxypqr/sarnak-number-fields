module

public import SarnakK.PhaseKTwoStep
public import SarnakK.MixedKBack

/-!
# Pruning after one horizontal approximation

Symmetrizing a retained set of arcs preserves the endpoint estimates.
A second pruning supplies an induced graph on which every vertex is
an endpoint. This makes all earlier coordinate estimates available
at every vertex of the next lift.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
open Overlap OrdinaryLaw MarkGraph Filter Flatten
variable {Z P S : Finset (𝓞 K)} {E G H : Arcs Z P}

theorem Network_refine {t ρ : ℝ} (hn : Network G S t)
    (hend : Ends G (fun z => z.val ∈ S)) (hsub : H ⊆ G)
    {V : 𝓞 K → Prop} (hv : Ends H (fun z => V z.val)) (hρ : 0 < ρ)
    (hp : 0 < P.card) (hmass : ρ*(P.card:ℝ)^2*Z.card < (H.card:ℝ)) :
    ∃ G' ⊆ G, ∃ S' ⊆ S, Network G' S' ρ ∧ Ends G' (fun z => z.val ∈ S') ∧
      ∀ x ∈ S', V x := by
  let F := H ∪ H.image Prod.swap
  let loc := fun a : ↥Z × ↥P => a.1.val
  have hF : F ⊆ G := by
    intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · exact hsub h
    obtain ⟨a,hnew,rfl⟩ := Finset.mem_image.mp h
    exact hn.symmetric _ _ (hsub hnew)
  have hV : Ends F (fun z => V z.val) := by
    intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · exact hv _ h
    obtain ⟨a,hnew,rfl⟩ := Finset.mem_image.mp h
    exact (hv _ hnew).symm
  have hs (a b) (he : (a,b) ∈ F) : (b,a) ∈ F := by
    rcases Finset.mem_union.mp he with h|h
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨(a,b),h,rfl⟩))
    obtain ⟨w,hw,hw'⟩ := Finset.mem_image.mp h
    have hw'' : w = (b,a) := by simpa using congrArg Prod.swap hw'
    exact Finset.mem_union.mpr (.inl (hw'' ▸ hw))
  let d := ρ*(P.card:ℝ)^2/2
  have hd : 0 < d := by unfold d; positivity
  have hm : 2*d*Z.card < (F.card:ℝ) := by
    have hcard : H.card ≤ F.card := Finset.card_le_card Finset.subset_union_left
    rw [show 2*d = ρ*(P.card:ℝ)^2 by unfold d; ring]
    exact hmass.trans_le (Nat.cast_le.mpr hcard)
  obtain ⟨S',hS',hs',_,hdeg⟩ := prune_edges F loc Z hs (fun a => a.1.property) hd.le hm
  let G' := induced F loc S'
  have hG' : G' ⊆ G := (Finset.filter_subset _ F).trans hF
  have hgood (x) (hx : x ∈ S') : x ∈ S ∧ V x := by
    have hh := hd.trans_le (hdeg x hx)
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hh)
    obtain ⟨hg,hax⟩ := Finset.mem_filter.mp ha
    subst x
    exact ⟨(hend a (hG' hg)).1,(hV a (Finset.mem_filter.mp hg).1).1⟩
  refine ⟨G',hG',S',fun x hx => (hgood _ hx).1,?_,
    fun a ha => (Finset.mem_filter.mp ha).2,fun x hx => (hgood _ hx).2⟩
  refine ⟨hn.prime,hn.injective,fun a b c h₁ h₂ => hn.unique _ _ _ (hG' h₁) (hG' h₂),
    ?_,fun a b ha => hn.distinct _ _ (hG' ha),hS',hs',hρ,?_⟩
  · intro a b h
    obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hs _ _ h,h₂,h₁⟩
  · intro x hx
    have he : induced G' loc S' = G' := by
      exact Finset.filter_true_of_mem fun a ha => (Finset.mem_filter.mp ha).2
    change d ≤ ((outgoing G' loc S' x).card:ℝ)
    unfold outgoing
    rw [he]
    exact hdeg _ hx

end SarnakK.PrimeTransfer.ArchPeriod
