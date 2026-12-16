module

public import SarnakK.RowSignMultiplication

/-!
# The mixed embedding matrix splits integral substitution in a finite normal extension
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw IntermediateField

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)

theorem time_basis_over_rat (e : Coordinates K) :
    ∃ B : Module.Basis J ℚ K, ∀ i, B i = (timeBasis e i : K) := by
  let b := (Pi.basisFun ℤ J).map e.toIntLinearEquiv.symm
  refine ⟨Module.Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) K b,?_⟩
  intro i
  rw [Module.Basis.localizationLocalization_apply]
  unfold b
  rw [Module.Basis.map_apply,Pi.basisFun_apply]
  rfl

variable {L : Type} [Field L] [CharZero L]

def splitRows (e : Coordinates K) (φ : J → K →ₐ[ℚ] L) : Matrix J J L :=
  Matrix.of fun i j => φ i (timeBasis e j : K)

theorem splitRows_mul (e : Coordinates K) (φ : J → K →ₐ[ℚ] L) (a : 𝓞 K) :
    splitRows e φ * (multBase e a).map (Int.castRingHom L) =
      Matrix.diagonal (fun i => φ i (a:K)) * splitRows e φ := by
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_apply]
  have hh := congrArg (fun x : 𝓞 K => φ i (algebraMap (𝓞 K) K x))
    (time_decomp e (a * timeBasis e j))
  simp only [map_sum,map_intCast,map_mul,zsmul_eq_mul] at hh
  rw [← show (∑ k, (e (a*timeBasis e j) k:L) * φ i (timeBasis e k:K)) =
    φ i (a:K) * splitRows e φ i j from hh]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
  rfl

theorem splitRows_nonsingular [IsAlgClosed L] (e : Coordinates K)
    (φ : J ≃ (K →ₐ[ℚ] L)) : (splitRows e φ).det ≠ 0 := by
  obtain ⟨B,hB⟩ := time_basis_over_rat e
  have he : splitRows e φ = (Algebra.embeddingsMatrixReindex ℚ L B φ).transpose := by
    ext i j
    change φ i (timeBasis e j:K) = φ i (B j)
    rw [hB]
  rw [he,Matrix.det_transpose,← pow_ne_zero_iff two_ne_zero,
    ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two]
  exact (map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr (Algebra.discr_not_zero_of_basis ℚ B)

set_option maxHeartbeats 1500000 in
theorem split_field (e : Coordinates K) :
    ∃ L : Type, ∃ _ : Field L, ∃ _ : NumberField L, ∃ _ : Algebra K L,
    ∃ _ : FiniteDimensional K L, ∃ _ : IsScalarTower ℚ K L,
    ∃ σ : J → L ≃ₐ[ℚ] L, ∃ V : Matrix J J L, IsUnit V.det ∧
      ∀ a : 𝓞 K, V * (multBase e a).map (Int.castRingHom L) =
        Matrix.diagonal (fun i => σ i (algebraMap K L (a:K))) * V := by
  let E := AlgebraicClosure K
  let F := normalClosure ℚ K E
  let _ : NumberField F := NumberField.mk
  let φ : J ≃ (K →ₐ[ℚ] E) :=
    (Fintype.equivOfCardEq ((Fintype.card_fin _).trans (Embeddings.card K E).symm)).trans
      (RingHom.equivRatAlgHom K E)
  let ψ : J → K →ₐ[ℚ] F := fun i => (φ i).codRestrict F.toSubalgebra
    (fun x => (φ i).fieldRange_le_normalClosure ⟨x,rfl⟩)
  let σ : J → F ≃ₐ[ℚ] F := fun i => AlgEquiv.ofBijective ((ψ i).liftNormal F)
    (AlgHom.bijective _)
  have hσ (i : J) (x : K) : σ i (algebraMap K F x) = ψ i x := by
    change ((ψ i).liftNormal F) (algebraMap K F x) = _
    rw [AlgHom.liftNormal_commutes]
    rfl
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    σ,splitRows e ψ,?_,?_⟩
  · rw [isUnit_iff_ne_zero]
    have he : F.val.mapMatrix (splitRows e ψ) = splitRows e φ := by ext i j; rfl
    apply (map_ne_zero_iff F.val F.val.injective).mp
    rw [AlgHom.map_det,he]
    exact splitRows_nonsingular e φ
  intro a
  simp_rw [hσ]
  exact splitRows_mul e ψ a

end SarnakK.SimLift
