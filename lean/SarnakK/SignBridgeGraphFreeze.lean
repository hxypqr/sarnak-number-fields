module

public import SarnakK.SignBridgeGraphSeparate

/-!
# Symmetrising a bipartite subgraph after fixing the edge data
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {i u k H N J D : ℕ}
    {A : BallSupply K} {B L X θ C M δ β c : ℝ} {P : Finset (𝓞 K)}
variable {Z R : Finset (𝓞 K)} {Q : ℕ} {F : ↥Z → 𝓞 K → ℂ}
    {E E' : Finset ((↥Z × ↥R) × (↥Z × ↥R))}

theorem Rich.restrict_cost (h : Rich Z R E F H Q N L X B C θ)
    (hsub : E' ⊆ E) (hs : ∀ e ∈ E', e.swap ∈ E')
    (ht : 0 ≤ θ) {m : ℕ} (hm : 0 < m) (hl : E.card ≤ m * E'.card) :
    Rich Z R E' F H Q N L X B C (θ/m) := by
  refine h.restrict hsub hs (div_le_self ht (by exact_mod_cast hm)) ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (Nat.cast_pos.mpr hm)]
  have hc := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hl)
    (show 0 ≤ (H:ℝ)^dK by positivity)
  rw [Nat.cast_mul] at hc
  exact h.dense.trans_le (hc.trans_eq (by ring))

theorem Rich.freeze {γ : Type} (h : Rich Z R E F H Q N L X B C θ)
    (ht : 0 ≤ θ) (hC : 0 < C)
    {bad : ↥Z → Finset (𝓞 K)} {m : ℕ} (hb : ∀ z, (bad z).card ≤ m)
    (hm : C * ((4*m:ℕ):ℝ) ≤ θ * R.card)
    (D : Finset γ) (colour : (↥Z × ↥R) × (↥Z × ↥R) → γ)
    (hc : ∀ a ∈ clearMarks E bad, colour a ∈ D) :
    ∃ t ∈ D, ∃ side : ↥Z → Bool, ∃ U ⊆ E,
      Rich Z R U F H Q N L X B C (θ/((8*D.card:ℕ):ℝ)) ∧
      U.Nonempty ∧ ∀ a ∈ U,
        a.1.2.val ∉ bad a.1.1 ∧ a.2.2.val ∉ bad a.2.1 ∧
        ((side a.1.1 = true ∧ side a.2.1 = false ∧ colour a = t) ∨
         (side a.2.1 = true ∧ side a.1.1 = false ∧ colour a.swap = t)) := by
  have hd : 4*(Fintype.card ↥Z * m * R.card) < E.card := by
    rw [Fintype.card_coe,show 4*(Z.card * m * R.card) = Z.card * R.card * (4*m) by ring]
    exact h.afford ht hC hm
  obtain ⟨t,hD,s,T,hT,hcard,hne,ht'⟩ := fixed_bipartite h.unique h.activeEdges
    h.symmetric (fun a ha => (h.distinct a ha).1) hb hd D colour hc
  let U := T ∪ T.image Prod.swap
  have htU : T ⊆ U := Finset.subset_union_left
  have htE : T ⊆ E := hT.trans (Finset.filter_subset _ _)
  have hu : U ⊆ E := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | hu'
    · exact htE ha
    obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hu'
    exact h.symmetric _ (htE hb')
  have hs : ∀ a ∈ U, a.swap ∈ U := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | hu'
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
    obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hu'
    rw [Prod.swap_swap]
    exact htU hb'
  have hp := Finset.card_pos.mpr (show D.Nonempty from ⟨_,hD⟩)
  refine ⟨t,hD,s,U,hu,h.restrict_cost hu hs ht (by positivity)
    (hcard.trans (Nat.mul_le_mul_left _ (Finset.card_le_card htU))),
    hne.mono htU,?_⟩
  intro a ha
  rcases Finset.mem_union.mp ha with ha | hu'
  · obtain ⟨hc,hl,hr⟩ := ht' a ha
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp (hT ha)
    exact ⟨h₁,h₂,Or.inl ⟨hl,hr,hc⟩⟩
  obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hu'
  obtain ⟨hc,hl,hr⟩ := ht' b hb'
  obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp (hT hb')
  exact ⟨h₂,h₁,Or.inr ⟨hl,hr,hc⟩⟩

end SarnakK.PrimeTransfer.MarkGraph
