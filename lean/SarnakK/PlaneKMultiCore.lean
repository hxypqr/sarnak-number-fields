module

public import SarnakK.PlaneKMultiPotential
public import SarnakK.PlaneKMulti

/-!
# A dense core of the derivative spectrum

All surviving coordinate lines are simultaneously Freiman of any
prescribed fixed order. Each nonempty line also has a uniform density
bound measured in the entire underlying group.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative

variable {G : Type} [AddCommGroup G] [Fintype G] {d m : ℕ}
  {H A : Set (Fin (d+1) → G)} {ψ : (Fin (d+1) → G) → AddChar G ℂ}
  {f : G → ℂ} {δ α : ℝ}

section Core

variable {X : Type} [Fintype X] [Nonempty X] {U : Set (Fin (d+1) → X)}

omit [Nonempty X] in
theorem linePotential_le {τ : ℝ} (ht : 0 ≤ τ) (U : Set (Fin (d+1) → X)) :
    linePotential τ U ≤ density U := by
  refine sub_le_self _ (mul_nonneg ht (Finset.sum_nonneg fun _ _ => ?_))
  exact Finset.expect_nonneg fun _ _ => by split <;> norm_num

theorem dense_core (ha : 0 < α) (hU : α ≤ density U) :
    ∃ W ⊆ U, α/2 ≤ density W ∧ ∀ j b, (line W j b).Nonempty →
      α/(2*((d:ℝ)+1)) ≤ density (line W j b) := by
  let τ := α/(2*((d:ℝ)+1))
  have ht : 0 ≤ τ := by unfold τ; positivity
  let P := Finset.univ.filter (fun W : Set (Fin (d+1) → X) => W ⊆ U)
  have hu : U ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Set.Subset.rfl⟩
  obtain ⟨W,hw,hm⟩ := Finset.exists_max_image P (linePotential τ) ⟨U,hu⟩
  have hw' : W ⊆ U := (Finset.mem_filter.mp hw).2
  refine ⟨W,hw',?_,fun j b hn => ?_⟩
  · have hc : ∑ j, activeLines U j ≤ (d:ℝ)+1 := by
      have hi (j : Fin (d+1)) : activeLines U j ≤ 1 :=
        Finset.expect_le Finset.univ_nonempty fun _ _ => by split <;> norm_num
      simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hi j
    refine le_trans ?_ ((hm U hu).trans (linePotential_le ht W))
    have he : τ*((d:ℝ)+1) = α/2 := by unfold τ; field_simp
    unfold linePotential
    linarith [mul_le_mul_of_nonneg_left hc ht]
  by_contra! hs
  obtain ⟨V,hV,hv⟩ := remove_short_line ht j b hn hs
  exact not_lt_of_ge (hm V (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hV.trans hw'⟩)) hv

end Core

theorem SpectrumGraph.core (h : SpectrumGraph f δ H ψ) (hm : 0 < m) (hd : 0 < δ) :
    ∃ A ⊆ H, multiDensity (d+1) m δ/2 ≤ density A ∧
      (∀ j b, FreimanOn (ψ ∘ insert j b) m (Derivative.line A j b).toFinset) ∧
      ∀ j b, (Derivative.line A j b).Nonempty →
        multiDensity (d+1) m δ/(2*((d:ℝ)+1)) ≤ density (Derivative.line A j b) := by
  obtain ⟨U,hU,hu,hf⟩ := h.freiman hm hd
  obtain ⟨W,hW,hw,hc⟩ := dense_core (multiDensity_pos _ _ hd) hu
  exact ⟨W,hW.trans hU,hw,fun j => FreimanLines.mono (hf j) hW,hc⟩

end SarnakK.Hecke.CoordinateInverse.Derivative
