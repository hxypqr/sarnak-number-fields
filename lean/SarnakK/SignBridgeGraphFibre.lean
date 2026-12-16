module

public import SarnakK.OverlapCounting

/-!
# Fixed data on a large set of ordered edges
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped BigOperators ComplexConjugate Classical

variable {α ι : Type*}

/-- Selecting the heaviest fibre works for both cardinality and correlation weights. -/
theorem heavy_fibre [Fintype ι] [Nonempty ι] (E : Finset α) (f : α → ι) (w : α → ℝ) :
    ∃ t : ι, ∑ a ∈ E, w a ≤ Fintype.card ι * ∑ a ∈ E.filter (fun a => f a = t), w a := by
  let v (t) := ∑ a ∈ E.filter (fun a => f a = t), w a
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  refine ⟨t,?_⟩
  calc
    _ = ∑ x : ι, v x := by
      simp only [v,Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    _ ≤ ∑ _x : ι, v t := Finset.sum_le_sum ht
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem fixed_colour (E : Finset α) (hE : E.Nonempty)
    (C : Finset ι) (c : α → ι) (hc : ∀ e ∈ E, c e ∈ C) :
    ∃ t ∈ C, E.card ≤ C.card * (E.filter fun e => c e = t).card := by
  obtain ⟨a,ha⟩ := hE
  let v (t) := (E.filter fun e => c e = t).card
  obtain ⟨t,ht,hm⟩ := C.exists_max_image v ⟨c a,hc a ha⟩
  refine ⟨t,ht,?_⟩
  have hs : E ⊆ C.biUnion (fun t => E.filter fun e => c e = t) :=
    fun e he => Finset.mem_biUnion.mpr ⟨_,hc e he,Finset.mem_filter.mpr ⟨he,rfl⟩⟩
  exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le_card_mul _ _ _ hm)

end SarnakK.Overlap
