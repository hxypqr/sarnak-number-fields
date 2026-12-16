module

public import SarnakK.CharBridgeExpansion

/-! # Passing from angular inversion on each fibre to the lattice sum -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField MeasureTheory Set SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ}
local notation "V" => mixedEmbedding.mixedSpace K

theorem signal_modes {I : Type*} (F : I → 𝓞 K → ℂ) (f : I → ℝ → ℂ)
    {X R : ℝ} (hX : 0 < X) (hs : ∀ i x, f i x ≠ 0 → x ≤ R)
    (g : 𝓞 K → ℂ) (hg : Summable g)
    (hf : ∀ J, HasSum (fun i => idealSignal (F i) (f i) X J) (elementSum g J)) :
    HasSum (fun i => ∑' J, idealSignal (F i) (f i) X J) (∑' x, g x) := by
  let e := Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌈R*X⌉₊
  let S := e.toFinset
  have hz (J) (hJ : J ∉ S) (i : I) : idealSignal (F i) (f i) X J = 0 := by
    have he : f i ((Ideal.absNorm J : ℝ) / X) = 0 := by
      by_contra h
      exact hJ (e.mem_toFinset.mpr
        (Nat.cast_le.mp (((div_le_iff₀ hX).mp (hs i _ h)).trans (Nat.le_ceil _))))
    rw [idealSignal,he,mul_zero]
  have hzero (J) (hJ : J ∉ S) : elementSum g J = 0 := by
    rw [← (hf J).tsum_eq]
    simp [hz J hJ]
  have ht := hasSum_sum (s := S) (f := fun J i => idealSignal (F i) (f i) X J)
    (a := elementSum g) (fun J _ => hf J)
  rw [← (elementSum_total hg).tsum_eq,tsum_eq_sum hzero]
  exact ht.congr_fun (fun i => tsum_eq_sum (fun J hJ => hz J hJ i))

theorem twistNorm_support {f : ℝ → ℂ} {r R : ℝ}
    (h : ∀ x, f x ≠ 0 → x ∈ Icc r R) (t x : ℝ) (hx : twistNorm t f x ≠ 0) :
    x ∈ Icc r R := h x (right_ne_zero_of_mul hx)

variable [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]
    (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem EigenResidue.expansion {η : MulChar (labelRing K b) ℂ}
    {C : 𝓞 K → ℂ} (hC : EigenResidue η C)
    {σ τ : ↥(normOne K) →ₜ* Circle}
    (hτ : ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * ((σ * τ) (normUnits K e) : ℂ) = 1)
    (t : ℝ) (W : C(V, ℂ)) (hW : HasCompactSupport W) {Q : ℝ} (hQ : 0 < Q)
    {r R : ℝ} (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    (h : ∀ x : ℝ, 0 < x → Summable (fun ν => radialCoeff μ τ W hW ν x)) :
    HasSum (fun ν => ∑' J, idealSignal (fun x => C x * angularFamily (σ * τ) ν (arch K x))
      (twistNorm t (radialCoeff μ τ W hW ν)) (Q ^ Module.finrank ℚ K) J)
      (∑' x, elementWeight C σ t W Q x) := by
  exact signal_modes _ _ (pow_pos hQ _)
    (fun i x hx => (twistNorm_support (radialCoeff_support μ τ W hW hs i) t x hx).2)
    _ (elementWeight_summable C σ t W hW hQ) (hC.element_expansion μ hτ t W hW hQ h)

end SarnakK.Hecke
