module

public import SarnakK.IdealExtension
public import SarnakK.ClassPole

/-!
# Lifting compatible local factors to principal ideals

A finite character reads the diagonal residue of an integral unit
at the places above b. Its inverse on the corrected idèle supplies
the prescribed value on the original generator.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ}

omit [NumberField K] in
theorem avoids_modulus {x : 𝓞 K} (hx : IsUnit (reduceLabel K b x))
    (v : HeightOneSpectrum (𝓞 K)) (hb : (b : 𝓞 K) ∈ v.asIdeal) : x ∉ v.asIdeal := by
  intro hm
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective y
  change reduceLabel K b z = y at hz
  have he : reduceLabel K b (x*z) = reduceLabel K b 1 := by
    rw [map_mul,hz,hy,map_one]
  have hd : x*z - 1 ∈ Ideal.span ({(b : 𝓞 K)} : Set (𝓞 K)) := Ideal.Quotient.eq.mp he
  have hv : x*z - 1 ∈ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr hb hd
  have h := v.asIdeal.sub_mem (v.asIdeal.mul_mem_right z hm) hv
  rw [sub_sub_cancel] at h
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)

def ReadsResidue (η : MulChar (labelRing K b) ℂ) (F : finiteUnits K →ₜ* Circle) : Prop :=
  ∀ (u : finiteUnits K) (x : 𝓞 K), IsUnit (reduceLabel K b x) →
    (∀ v : HeightOneSpectrum (𝓞 K), (b : 𝓞 K) ∈ v.asIdeal →
      u.val.val.2 v = algebraMap (𝓞 K) (v.adicCompletion K) x) →
    (F u : ℂ) = η (reduceLabel K b x)

variable {η : MulChar (labelRing K b) ℂ} {F : finiteUnits K →ₜ* Circle}

theorem ReadsResidue.at_unit (h : ReadsResidue η F) (u : finiteUnits K) (e : (𝓞 K)ˣ)
    (he : u.val = IdeleGroup.unitEmbedding (𝓞 K) K
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom e)) :
    (F u : ℂ) = η (reduceLabel K b e.val) := by
  refine h u e.val (e.isUnit.map _) ?_
  intro v _
  rw [he]
  rfl

theorem ReadsResidue.local_trivial (h : ReadsResidue η F)
    (v : HeightOneSpectrum (𝓞 K)) (hv : (b : 𝓞 K) ∉ v.asIdeal)
    (z : (v.adicCompletion K)ˣ) (hz : z ∈ (v.adicCompletionIntegers K).units) :
    F ⟨_,local_mem_finiteUnits v z hz⟩ = 1 := by
  let := Classical.decEq (HeightOneSpectrum (𝓞 K))
  let u : finiteUnits K := ⟨_,local_mem_finiteUnits v z hz⟩
  have hc : (F u : ℂ) = η (reduceLabel K b 1) := by
    refine h u 1 (by rw [map_one]; exact isUnit_one) ?_
    intro w hw
    have hn : w ≠ v := by rintro rfl; exact hv hw
    rw [map_one]
    change Pi.mulSingle (M := fun t : HeightOneSpectrum (𝓞 K) => t.adicCompletion K)
      v (z : v.adicCompletion K) w = 1
    rw [Pi.mulSingle_eq_of_ne hn]
  rw [map_one, η.map_one] at hc
  exact Circle.coe_eq_one.mp hc

theorem ReadsResidue.correction (h : ReadsResidue η F) (u : finiteUnits K)
    (x : 𝓞 K) (hx : x ≠ 0) (hu : IsUnit (reduceLabel K b x))
    (he : ∀ v : HeightOneSpectrum (𝓞 K), x ∉ v.asIdeal →
      (u.val * diagonalInteger x hx).val.2 v = 1) :
    (F u : ℂ)⁻¹ = η (reduceLabel K b x) := by
  rw [← Circle.coe_inv, ← map_inv F u]
  refine h u⁻¹ x hu ?_
  intro v hb
  have hh : u.val.val.2 v * algebraMap (𝓞 K) (v.adicCompletion K) x = 1 :=
    he v (avoids_modulus hu v hb)
  have hi : u.val.val.2 v * u.val.inv.2 v = 1 :=
    congrArg (fun d : AdeleRing (𝓞 K) K => d.2 v) u.val.val_inv
  exact mul_left_cancel₀ (placeUnit v u.val).ne_zero (hi.trans hh.symm)

end SarnakK.Hecke
