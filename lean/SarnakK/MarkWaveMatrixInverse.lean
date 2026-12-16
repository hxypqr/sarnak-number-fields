module

public import SarnakK.MarkWaveMatrixHeight

/-!
# Height control for inverses between two real coordinate systems

The source and target index types need not coincide. A real linear
equivalence with rational entries has an inverse with rational entries
of bounded height.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open Matrix
open scoped Classical BigOperators

theorem matrix_inverse {I J : Type} [Fintype I] [Fintype J] {b : ℕ} (A : Matrix I J ℚ)
    (e : (J → ℝ) ≃ₗ[ℝ] (I → ℝ)) (hi : Fintype.card I ≤ b)
    (hn : ∀ i j, (A i j).num.natAbs ≤ b) (hd : ∀ i j, (A i j).den ≤ b)
    (he : ∀ v i, e v i = ∑ j, (A i j:ℝ)*v j) :
    ∃ M : Matrix J I ℚ, (∀ j i, (M j i).num.natAbs ≤ inverseCost b) ∧
      (∀ j i, (M j i).den ≤ inverseCost b) ∧
      ∀ v j, e.symm v j = ∑ i, (M j i:ℝ)*v i := by
  let σ : J ≃ I := Fintype.equivOfCardEq (by
    simpa only [Module.finrank_pi] using e.finrank_eq)
  let Q : Matrix I I ℚ := Matrix.of fun i j => A i (σ.symm j)
  let f := Rat.castHom ℝ
  have hQ : MatrixSize b Q := fun i j => ⟨hn i _,hd i _⟩
  have ha (v : I → ℝ) : f.mapMatrix Q *ᵥ v = e (v ∘ σ) := by
    funext i
    rw [he]
    change (∑ j, (A i (σ.symm j) : ℝ)*v j) = _
    rw [← Equiv.sum_comp σ (fun j => (A i (σ.symm j):ℝ)*v j)]
    simp only [Equiv.symm_apply_apply,Function.comp_apply]
  have hinj : Function.Injective (f.mapMatrix Q).mulVec := by
    intro v w hvw
    rw [ha,ha] at hvw
    funext i
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun (e.injective hvw) (σ.symm i)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  rw [← f.map_det] at hu
  have hdet : Q.det ≠ 0 := fun hz => hu.ne_zero (by rw [hz,map_zero])
  have hb := hQ.inverse hi hdet
  refine ⟨Matrix.of fun j i => Q⁻¹ (σ j) i,fun j i => (hb _ _).1,
    fun j i => (hb _ _).2,fun v j => ?_⟩
  let w := (e.symm v) ∘ σ.symm
  have hw : f.mapMatrix Q *ᵥ w = v := by
    rw [ha,show w ∘ σ = e.symm v by ext i; simp [w],LinearEquiv.apply_symm_apply]
  have h₁ : f.mapMatrix Q⁻¹ *ᵥ v = w := by
    rw [← hw,mulVec_mulVec,← map_mul,Q.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet),
      map_one,one_mulVec]
  change _ = (f.mapMatrix Q⁻¹ *ᵥ v) (σ j)
  rw [h₁]
  simp [w]

end SarnakK.PrimeTransfer.MarkWave
