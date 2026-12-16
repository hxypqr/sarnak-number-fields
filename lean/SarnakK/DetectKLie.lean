module

public import SarnakK.DetectKModel

/-!
# Lie group structure from polynomial multiplication and inversion
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke Lifting Topology
open scoped Classical BigOperators Manifold ContDiff

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}

theorem smooth_eval {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MvPolynomial I ℚ) (x : E → I → ℝ) (hx : ∀ i, ContDiff ℝ ∞ fun v => x v i) :
    ContDiff ℝ ∞ fun v => P.eval₂ (algebraMap ℚ ℝ) (x v) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C]; exact contDiff_const
  | add P Q hp hq => simp only [MvPolynomial.eval₂_add]; exact hp.add hq
  | mul_X P i hp => simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]; exact hp.mul (hx i)

variable {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)

namespace CentralData

include A in
theorem inverse_smooth : ContDiff ℝ ∞ (fun x : X.I → ℝ => X.coord ((X.coord.symm x)⁻¹)) := by
  apply contDiff_pi.mpr
  intro i
  obtain ⟨p,_,he⟩ := (A.law.formula i).1
  simp only [he,Equiv.apply_symm_apply]
  exact smooth_eval p id (fun i => contDiff_apply ℝ _ i)

include A in
theorem product_smooth : ContDiff ℝ ∞
    (fun x : (X.I → ℝ) × (X.I → ℝ) => X.coord (X.coord.symm x.1 * X.coord.symm x.2)) := by
  apply contDiff_pi.mpr
  intro i
  obtain ⟨p,_,he⟩ := (A.law.formula i).2
  simp only [he,Equiv.apply_symm_apply]
  apply smooth_eval p (fun x : (X.I → ℝ) × (X.I → ℝ) => Sum.elim x.1 x.2)
  rintro (j|j)
  · exact (contDiff_apply ℝ _ j).comp contDiff_fst
  exact (contDiff_apply ℝ _ j).comp contDiff_snd

local notation "𝒾" => 𝓘(ℝ, X.I → ℝ)

include A in
theorem lie_group : letI := X.euclidean; letI := X.globalChart
    LieGroup 𝒾 ∞ X.G := by
  let _ := X.euclidean
  let _ := X.globalChart
  let _ := X.smooth_manifold
  let _ : ContMDiffMul 𝒾 ∞ X.G := by
    constructor
    apply ContMDiff.of_comp_isOpenEmbedding X.euclidean_open
    have hh : ContMDiff ((𝒾).prod 𝒾) 𝓘(ℝ, (X.I → ℝ) × (X.I → ℝ)) ∞
        (fun p : X.G × X.G => (X.coord p.1,X.coord p.2)) :=
      (X.coordinate_smooth.comp contMDiff_fst).prodMk_space
        (X.coordinate_smooth.comp contMDiff_snd)
    simpa only [Function.comp_def,Equiv.symm_apply_apply] using A.product_smooth.contMDiff.comp hh
  constructor
  apply ContMDiff.of_comp_isOpenEmbedding X.euclidean_open
  simpa only [Function.comp_def,Equiv.symm_apply_apply] using
    A.inverse_smooth.contMDiff.comp X.coordinate_smooth

include A in
theorem group_topology : letI := X.euclidean; IsTopologicalGroup X.G := by
  let _ := X.euclidean
  let _ := X.globalChart
  let _ := A.lie_group
  exact topologicalGroup_of_lieGroup 𝒾 ∞

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
