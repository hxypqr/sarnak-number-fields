module

public import SarnakK.SignBridgeGraphClear
public import SarnakK.SignBridgeGraphOriented

/-!
# A directed bipartite graph with one choice of common edge data
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped BigOperators ComplexConjugate Classical

variable {ι β X γ : Type} [Fintype ι] [Fintype X] {P : Finset β}
    {v : ι × ↥P → X → ℂ} {E : Finset ((ι × ↥P) × (ι × ↥P))}
    {bad : ι → Finset β} {M : ℕ}

theorem fixed_bipartite (ht : UniqueTargets v (fun a => a.2.val)) (he : E ⊆ active v)
    (hs : ∀ e ∈ E, e.swap ∈ E) (hne : ∀ e ∈ E, e.1.1 ≠ e.2.1)
    (hb : ∀ i, (bad i).card ≤ M) (hd : 4*(Fintype.card ι * M * P.card) < E.card)
    (C : Finset γ) (data : (ι × ↥P) × (ι × ↥P) → γ)
    (hc : ∀ e ∈ clearMarks E bad, data e ∈ C) :
    ∃ t ∈ C, ∃ side : ι → Bool, ∃ E' ⊆ clearMarks E bad,
      E.card ≤ 8 * C.card * E'.card ∧ E'.Nonempty ∧
      ∀ e ∈ E', data e = t ∧ side e.1.1 = true ∧ side e.2.1 = false := by
  have hcost := clearMarks_cost ht he hs hb
  have hpos : (clearMarks E bad).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t,ht',hc'⟩ := fixed_colour _ hpos C data hc
  let U := (clearMarks E bad).filter fun e => data e = t
  have hsub : U ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  obtain ⟨f,hf⟩ := oriented_cut U (fun e => e.1.1) (fun e => e.2.1)
    (fun e h => hne e (hsub h))
  let V := U.filter fun e => f e.1.1 = true ∧ f e.2.1 = false
  have hm : E.card ≤ 8 * C.card * V.card := by
    calc
      _ ≤ 2 * (clearMarks E bad).card := by omega
      _ ≤ 2 * (C.card * (4 * V.card)) :=
        Nat.mul_le_mul_left _ (hc'.trans (Nat.mul_le_mul_left _ hf))
      _ = _ := by ring
  refine ⟨t,ht',f,V,(Finset.filter_subset _ _).trans (Finset.filter_subset _ _),hm,?_,?_⟩
  · by_contra hv
    rw [Finset.not_nonempty_iff_eq_empty.mp hv,Finset.card_empty,mul_zero] at hm
    omega
  · intro e h
    obtain ⟨hu,hside⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_filter.mp hu).2,hside⟩

end SarnakK.Overlap
