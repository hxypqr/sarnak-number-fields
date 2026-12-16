module

public import SarnakK.DetectKMalcev
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Analysis.Convex.Contractible

/-!
# A global chart on each polynomial group
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke Lifting Topology
open scoped Classical BigOperators Manifold ContDiff

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    (X : PolynomialSpace e)

@[instance_reducible] def euclidean : TopologicalSpace X.G := TopologicalSpace.induced X.coord inferInstance

def coordHomeo : letI := X.euclidean; X.G ≃ₜ (X.I → ℝ) :=
  letI := X.euclidean
  X.coord.toHomeomorphOfIsInducing ⟨rfl⟩

theorem euclidean_open : letI := X.euclidean; IsOpenEmbedding X.coord :=
  letI := X.euclidean
  X.coordHomeo.isOpenEmbedding

@[instance_reducible] def globalChart : letI := X.euclidean; ChartedSpace (X.I → ℝ) X.G :=
  letI := X.euclidean
  X.euclidean_open.singletonChartedSpace

theorem contractible : letI := X.euclidean; ContractibleSpace X.G :=
  letI := X.euclidean
  X.coordHomeo.contractibleSpace

theorem euclidean_t2 : letI := X.euclidean; T2Space X.G :=
  letI := X.euclidean
  X.euclidean_open.isEmbedding.t2Space

theorem coordinate_smooth : letI := X.euclidean; letI := X.globalChart
    ContMDiff 𝓘(ℝ, X.I → ℝ) 𝓘(ℝ, X.I → ℝ) ∞ X.coord :=
  letI := X.euclidean
  contMDiff_isOpenEmbedding X.euclidean_open

theorem smooth_manifold : letI := X.euclidean; letI := X.globalChart
    IsManifold 𝓘(ℝ, X.I → ℝ) ∞ X.G :=
  letI := X.euclidean
  X.euclidean_open.isManifold_singleton

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
