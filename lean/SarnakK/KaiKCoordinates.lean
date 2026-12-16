module

public import SarnakK.KaiKResidues

/-!
# Relabelling the domain and summand of Kai's theorem
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators

variable {K E I J : Type} [Field K] [NumberField K] [AddCommGroup E] [Module (𝓞 K) E]
  [Fintype I]
local notation "dK" => Module.finrank ℚ K

namespace Kai

def relabel (f : E ≃+ (I → ℤ)) : E ≃+ (Fin (Fintype.card I) → ℤ) :=
  f.trans (AddEquiv.arrowCongr (Fintype.equivFin I) (AddEquiv.refl ℤ))

/-- Transport the height test along the relabelling of the axes. -/
theorem relabel_height {e : Coordinates K} {f : E ≃+ (I → ℤ)} {N : ℕ}
    {H : ℝ} {b : 𝓞 K} {L : E →ₗ[𝓞 K] 𝓞 K} (h : FormHeight e f N H b L) :
    (∀ j, |(e b j:ℝ)| / N ≤ H) ∧
      ∀ i : Fin (Fintype.card I), ∀ j,
        |(e (pull (relabel f) L (Pi.single i 1)) j:ℝ)| ≤ H := by
  refine ⟨h.1,?_⟩
  intro i j
  let σ := Fintype.equivFin I
  have hi : (relabel f).symm (Pi.single i 1) = f.symm (Pi.single (σ.symm i) 1) := by
    apply congrArg f.symm
    ext k
    change (Pi.single i 1 : Fin (Fintype.card I) → ℤ) (σ k) =
      (Pi.single (σ.symm i) 1 : I → ℤ) k
    simp [Pi.single_apply,σ.eq_symm_apply]
  change |(e (L ((relabel f).symm (Pi.single i 1))) j:ℝ)| ≤ H
  rw [hi]
  exact h.2 _ _

/-- Relabelling the real coordinates leaves product volume unchanged.
The integral points of the new body are exactly the mapped input points. -/
theorem relabel_body (f : E ≃+ (I → ℤ)) {N : ℕ} {Ω : Set (I → ℝ)}
    (hc : Convex ℝ Ω) (hm : MeasurableSet Ω) (hb : ∀ y ∈ Ω, ∀ i, |y i| ≤ N)
    {D : Finset E} (hD : ∀ x, x ∈ D ↔ (fun i => (f x i:ℝ)) ∈ Ω) :
    ∃ W : Set (Fin (Fintype.card I) → ℝ),
      Convex ℝ W ∧ MeasurableSet W ∧ (∀ y ∈ W, ∀ i, |y i| ≤ N) ∧
      volume.real W = volume.real Ω ∧
      ∀ x, x ∈ D.map (relabel f).toEquiv.toEmbedding ↔ (fun i => (x i : ℝ)) ∈ W := by
  let σ := Fintype.equivFin I
  let a := MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)
  have ha : MeasurePreserving a :=
    volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
  refine ⟨a ⁻¹' Ω,?_,hm.preimage ha.measurable,?_,?_,?_⟩
  · intro x hx y hy r s hr hs hrs
    exact hc hx hy hr hs hrs
  · intro y hy i
    have h := hb _ (show a y ∈ Ω from hy) (σ.symm i)
    change |y (σ (σ.symm i))| ≤ _ at h
    rwa [σ.apply_symm_apply] at h
  · exact congrArg ENNReal.toReal (ha.measure_preimage hm.nullMeasurableSet)
  intro x
  obtain ⟨u,rfl⟩ := (relabel f).surjective x
  rw [Finset.mem_map_equiv]
  change (relabel f).symm ((relabel f) u) ∈ D ↔ _
  rw [AddEquiv.symm_apply_apply,hD]
  change (fun i => (f u i:ℝ)) ∈ Ω ↔ (fun i => (f u (σ.symm (σ i)):ℝ)) ∈ Ω
  simp

/-- The sum over integer lattice points is exactly the original sum. -/
theorem pull_sum {d : ℕ} (f : E ≃+ (Fin d → ℤ))
    (D : Finset E) (s : Finset J) (b : J → 𝓞 K) (L : J → E →ₗ[𝓞 K] 𝓞 K) :
    (∑ z ∈ D.map f.toEquiv.toEmbedding, ∏ j : Fin s.card,
      principalMangoldt (b (s.equivFin.symm j) + pull f (L (s.equivFin.symm j)) z)) =
      ∑ x ∈ D, ∏ j ∈ s, principalMangoldt (b j + L j x) := by
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx (j : J) : pull f (L j) (f x) = L j x := by
    change L j (f.symm (f x)) = L j x
    rw [f.symm_apply_apply]
  change (∏ j : Fin s.card, principalMangoldt
    (b (s.equivFin.symm j) + pull f (L (s.equivFin.symm j)) (f x))) = _
  simp only [hx]
  exact (s.equivFin.symm.prod_comp (fun j : s => principalMangoldt (b j + L j x))).trans
    (Finset.prod_attach s (fun j => principalMangoldt (b j + L j x)))

end Kai
end SarnakK.PrimeClasses
