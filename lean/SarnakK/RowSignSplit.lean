module

public import SarnakK.RowSignNormal
public import SarnakK.RowSignTerminal

/-!
# The actual homogeneous matrices satisfy every hypothesis of the terminal argument
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Overlap ColourMatrix OrbitOrders Matrix
open scoped Classical BigOperators ComplexConjugate

open Closure
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)

theorem sym_inverse {σ R : Type} [Field R] [Fintype σ] [DecidableEq σ]
    (V : Matrix σ σ R) (hV : IsUnit V.det) (d : ℕ) :
    Function.Injective (fun x => symPower d V⁻¹ *ᵥ x) := by
  intro x y he
  have h := congrArg (fun a => symPower d V *ᵥ a) he
  change symPower d V *ᵥ symPower d V⁻¹ *ᵥ x = symPower d V *ᵥ symPower d V⁻¹ *ᵥ y at h
  rw [mulVec_mulVec,mulVec_mulVec,← symPower_mul,nonsing_inv_mul V hV,symPower_one,
    one_mulVec,one_mulVec] at h
  exact h

theorem sym_conjugate {σ R : Type} [Field R] [Fintype σ] [DecidableEq σ]
    (V : Matrix σ σ R) (hV : IsUnit V.det) (d : ℕ) (A : Matrix σ σ R) (v : σ → R)
    (he : V * A = Matrix.diagonal v * V) (x : Powers σ d → R) (m : Powers σ d) :
    (symPower d V⁻¹ *ᵥ symPower d A *ᵥ x) m = weight v m * (symPower d V⁻¹ *ᵥ x) m := by
  have hc : A * V⁻¹ = V⁻¹ * Matrix.diagonal v := by
    calc
      _ = (V⁻¹ * V) * A * V⁻¹ := by rw [nonsing_inv_mul V hV,one_mul]
      _ = _ := by rw [mul_assoc V⁻¹,he,mul_assoc,mul_assoc,mul_nonsing_inv V hV,mul_one]
  rw [mulVec_mulVec,← symPower_mul,hc,symPower_mul,symPower_diagonal,← mulVec_mulVec]
  simp [Matrix.mulVec,Matrix.diagonal_apply,dotProduct]

set_option maxHeartbeats 1400000 in
theorem pullMatrix_substitution (e : Coordinates K) {d : ℕ} (hd : 0 < d) :
    Substitution (pullMatrix e d) d := by
  refine ⟨pullMatrix_colour e d,hd,pullMatrix_polynomial e d,?_⟩
  obtain ⟨L,_,_,_,_,_,σ,V,hV,hσ⟩ := split_field e
  choose z hz using fun m : Powers J d => weight_factor (R := L) m
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    Powers J d,fun x => symPower d V⁻¹ *ᵥ x,sym_inverse V hV d,fun m i => σ (z m i),?_⟩
  intro a x m
  dsimp only
  rw [pullMatrix,symPower_map,sym_conjugate V hV d _ _ (hσ a),hz]
  rfl

end SarnakK.SimLift
