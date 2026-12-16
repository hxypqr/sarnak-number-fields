module

public import SarnakK.DetectKCompatible

/-!
# Rational subgroups, filtration layers and the central line
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke Lifting Topology
open scoped Classical BigOperators Manifold ContDiff

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}


variable {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)

namespace CentralData

theorem plane_topology (H : Subgroup X.G) (V : Submodule ℝ (X.I → ℝ))
    (h : Set.range (fun x : ↥H => A.firstKind x.val) = (V : Set (X.I → ℝ))) :
    letI := X.euclidean; IsClosed (H : Set X.G) ∧ IsPathConnected (H : Set X.G) := by
  let _ := X.euclidean
  have he : (H : Set X.G) = A.firstHomeo.symm '' (V : Set (X.I → ℝ)) := by
    rw [← h]
    ext x
    constructor
    · intro hx
      refine ⟨A.firstHomeo x,⟨⟨x,hx⟩,(A.first_homeo_eq _).symm⟩,A.firstHomeo.symm_apply_apply _⟩
    rintro ⟨_,⟨y,rfl⟩,rfl⟩
    dsimp only
    rw [← A.first_homeo_eq,A.firstHomeo.symm_apply_apply]
    exact y.property
  rw [he]
  exact ⟨A.firstHomeo.symm.isClosedMap _ V.closed_of_finiteDimensional,
    (V.convex.isPathConnected ⟨0,V.zero_mem⟩).image A.firstHomeo.symm.continuous⟩

theorem closed_connected {B : ℕ} (H : Subgroup X.G)
    (h : PlaneHeight B (Set.range fun x : ↥H => A.firstKind x.val)) :
    letI := X.euclidean; IsClosed (H : Set X.G) ∧ IsPathConnected (H : Set X.G) := by
  obtain ⟨S,hS,_⟩ := h
  exact A.plane_topology H _ hS

theorem layers_closed_connected (d : ℕ) :
    letI := X.euclidean; IsClosed (A.layer d : Set X.G) ∧ IsPathConnected (A.layer d : Set X.G) :=
  A.plane_topology _ _ (A.layer_span d)

theorem axis_closed_connected :
    letI := X.euclidean; IsClosed (A.axisGroup : Set X.G) ∧ IsPathConnected (A.axisGroup : Set X.G) :=
  A.plane_topology _ _ A.first_line

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
