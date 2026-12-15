module

public import SarnakK.ResidueOrbit
public import SarnakK.ForbiddenColours

/-!
# Nonunit labels in an enlarged prime sum

The analytic residue character vanishes on nonunits. The combinatorial
character instead takes the value at a default unit. The resulting
error is paid only on rational colours dividing the modulus.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open SarnakK.Overlap SarnakK.ColourMatrix
open scoped NumberField BigOperators Classical

variable {K I : Type} [Field K] [NumberField K] [Fintype I]

def nonunitLabels (l : I → 𝓞 K) (b : ℕ) : Finset I :=
  Finset.univ.filter fun p => ¬ IsUnit (reduceLabel K b (l p))

theorem nonunit_count (l : I → 𝓞 K)
    (hp : ∀ p, Prime (Ideal.span {l p}))
    (hi : Function.Injective (fun p => Ideal.span ({l p} : Set (𝓞 K))))
    {b : ℕ} (hb : 0 < b) :
    (nonunitLabels l b).card ≤ b.primeFactors.card * Module.finrank ℚ K := by
  let P := Finset.univ.image l
  have hinj : Function.Injective l := by
    intro i j h
    apply hi
    change Ideal.span ({l i} : Set (𝓞 K)) = Ideal.span {l j}
    rw [h]
  have hp' : ∀ q ∈ P, Prime (Ideal.span {q}) := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hq
    exact hp p
  have hi' : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P := by
    intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg l (hi h)
  have hsub : (nonunitLabels l b).image l ⊆ markedLabels P b.primeFactors := by
    intro x hx
    obtain ⟨p,hp₀,rfl⟩ := Finset.mem_image.mp hx
    have hn := (Finset.mem_filter.mp hp₀).2
    have hr := (rationalBelow_spec (hp p)).1
    have hd : rationalBelow (l p) ∣ b := by
      by_contra h
      exact hn (prime_residue_unit (hp p) (hr.coprime_iff_not_dvd.mpr h))
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,
      Nat.mem_primeFactors.mpr ⟨hr,hd,hb.ne'⟩⟩
  exact (Finset.card_image_of_injective _ hinj).symm.le.trans
    ((Finset.card_le_card hsub).trans (markedLabels_card P b.primeFactors hp' hi'))

theorem zero_extension_cost (l : I → 𝓞 K)
    (hp : ∀ p, Prime (Ideal.span {l p}))
    (hi : Function.Injective (fun p => Ideal.span ({l p} : Set (𝓞 K))))
    {b : ℕ} (hb : 0 < b)
    (χ : MulChar (labelRing K b) ℂ) (c : I → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ p, ‖c p‖ ≤ L) (v : I → ℂ) (hv : ∀ p, ‖v p‖ = 1)
    (he : ∀ p, IsUnit (reduceLabel K b (l p)) → χ (reduceLabel K b (l p)) = v p) :
    ‖∑ p, c p * v p‖ ≤ ‖∑ p, c p * χ (reduceLabel K b (l p))‖ +
      (b.primeFactors.card : ℝ) * Module.finrank ℚ K * L := by
  let r := fun p => c p * χ (reduceLabel K b (l p))
  have hs : (∑ p, c p * v p) = (∑ p, r p) + ∑ p ∈ nonunitLabels l b, c p * v p := by
    rw [nonunitLabels, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : IsUnit (reduceLabel K b (l p))
    · simp [r, h, he p h]
    · simp [r, h, χ.map_nonunit h]
  rw [hs]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ p ∈ nonunitLabels l b, ‖c p * v p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ nonunitLabels l b, L := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [norm_mul,hv,mul_one]
      exact hc p
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast nonunit_count l hp hi hb) hL

end SarnakK.Frequency
