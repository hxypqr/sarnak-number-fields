module

public import SarnakK.ResidueRays
public import SarnakK.NormPowerTest

/-!
# A pole on the principal ideals forces both characters to be trivial

The angular function is written on the mixed space, invariant under
positive scalar multiplication. Continuity is required only where
every archimedean coordinate is nonzero. The test uses all nonzero
integral elements in the specified residue classes, including composites.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open NumberField SarnakK.ColourMatrix
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ}

def OnPrincipal (χ : MulChar (labelRing K b) ℂ) (φ : mixedEmbedding.mixedSpace K → ℂ)
    (t : ℝ) : Prop :=
  ∀ p : 𝓞 K, p ≠ 0 → IsUnit (reduceLabel K b p) →
    χ (reduceLabel K b p) * φ (arch K p) =
      Complex.exp (((t * Real.log (Ideal.absNorm (Ideal.span {p}) : ℝ) : ℝ) : ℂ) * Complex.I)

theorem progression_trivial (hb : 0 < b) (χ : MulChar (labelRing K b) ℂ)
    (φ : mixedEmbedding.mixedSpace K → ℂ) (h1 : φ 1 = 1)
    (hhom : ∀ r : ℝ, 0 < r → ∀ p : 𝓞 K, p ≠ 0 → φ (r • arch K p) = φ (arch K p))
    {t : ℝ} (hp : OnPrincipal χ φ t) : t = 0 := by
  let D := Module.finrank ℚ K
  have hd : 0 < (D : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  suffices t * (D : ℝ) = 0 from (mul_eq_zero.mp this).resolve_right hd.ne'
  apply norm_power_test hb
  intro n
  let m := n * b + 1
  have hm : 0 < m := Nat.succ_pos _
  have hz : reduceLabel K b (b : 𝓞 K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hr : reduceLabel K b (m : 𝓞 K) = 1 := by
    unfold m
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, map_add, map_mul, hz, mul_zero,
      map_one, zero_add]
  have hu : IsUnit (reduceLabel K b (m : 𝓞 K)) := by rw [hr]; exact isUnit_one
  have he : arch K (m : 𝓞 K) = (m : ℝ) • arch K 1 := by
    rw [map_natCast, map_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
  have hφ : φ (arch K (m : 𝓞 K)) = 1 := by
    rw [he, hhom _ (Nat.cast_pos.mpr hm) 1 one_ne_zero, map_one, h1]
  have ht := hp (m : 𝓞 K) (Nat.cast_ne_zero.mpr hm.ne') hu
  rw [hr, χ.map_one, hφ, one_mul, Ideal.absNorm_span_natCast,
    NumberField.RingOfIntegers.rank K, Nat.cast_pow, Real.log_pow] at ht
  have hm' : (m : ℝ) = (n : ℝ) * b + 1 := by simp [m]
  rw [← hm', mul_assoc]
  exact ht.symm

theorem constant_on_rays (hb : 0 < b) (χ : MulChar (labelRing K b) ℂ)
    (φ : mixedEmbedding.mixedSpace K → ℂ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ p : 𝓞 K, p ≠ 0 → φ (r • arch K p) = φ (arch K p))
    (h : OnPrincipal χ φ 0)
    (c : 𝓞 K) (hc : IsUnit (reduceLabel K b c))
    (x : mixedEmbedding.mixedSpace K) (hx : x ≠ 0) (hφ : ContinuousAt φ x) :
    χ (reduceLabel K b c) * φ x = 1 := by
  let f := fun y => χ (reduceLabel K b c) * φ y
  have hf : ContinuousAt f x := continuousAt_const.mul hφ
  change f x = 1
  by_contra hne
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp hf _ (dist_pos.mpr (Ne.symm hne))
  obtain ⟨p,r,he,hr,hnear⟩ := coset_rays hb c x (lt_min hδ (dist_pos.mpr (Ne.symm hx)))
  have hp : p ≠ 0 := by
    intro hzero
    rw [hzero, map_zero, smul_zero] at hnear
    exact lt_irrefl _ (lt_of_lt_of_le hnear (min_le_right _ _))
  have hu : IsUnit (reduceLabel K b p) := by rw [he]; exact hc
  have hv : f (r • arch K p) = 1 := by
    unfold f
    rw [hhom r hr p hp, ← he, h p hp hu, zero_mul, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero]
  have hbad := hclose (lt_of_lt_of_le hnear (min_le_left _ _))
  rw [hv] at hbad
  exact lt_irrefl _ hbad

theorem principal_pole (hb : 0 < b) (χ : MulChar (labelRing K b) ℂ)
    (φ : mixedEmbedding.mixedSpace K → ℂ) (h1 : φ 1 = 1)
    (hhom : ∀ r : ℝ, 0 < r → ∀ p : 𝓞 K, p ≠ 0 → φ (r • arch K p) = φ (arch K p))
    (hcont : ∀ x, mixedEmbedding.norm x ≠ 0 → ContinuousAt φ x)
    {t : ℝ} (hp : OnPrincipal χ φ t) :
    t = 0 ∧ χ = 1 ∧ ∀ x, mixedEmbedding.norm x ≠ 0 → φ x = 1 := by
  have ht := progression_trivial hb χ φ h1 hhom hp
  subst t
  refine ⟨rfl, MulChar.eq_one_iff.mpr ?_,?_⟩
  · intro a
    obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective (a.val : labelRing K b)
    change reduceLabel K b c = a.val at hc
    have hcu : IsUnit (reduceLabel K b c) := by rw [hc]; exact a.isUnit
    have he := constant_on_rays hb χ φ hhom hp c hcu 1 one_ne_zero
      (hcont 1 (by rw [map_one]; exact one_ne_zero))
    rwa [h1, mul_one, hc] at he
  · intro x hx
    have hne : x ≠ 0 := fun h => hx (by rw [h,map_zero])
    have he := constant_on_rays hb χ φ hhom hp 1 (by rw [map_one]; exact isUnit_one)
      x hne (hcont x hx)
    rwa [map_one, χ.map_one, one_mul] at he

end SarnakK.Frequency
