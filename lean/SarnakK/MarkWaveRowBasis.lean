module

public import SarnakK.MarkWaveWeightedPivots
public import SarnakK.MarkWaveMatrixProduct

/-!
# A full-rank subsystem with nested row spans
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open Submodule Matrix
open scoped Classical BigOperators

variable {I J : Type} [Fintype I] [Fintype J]

theorem pivot_basis (A : Matrix I J ℝ) (w : I → ℕ) (ha : Function.Injective A.mulVec) :
    ∃ t : Finset I, ∃ e : (J → ℝ) ≃ₗ[ℝ] (↥t → ℝ),
      (∀ x j, e x j = (A *ᵥ x) j.val) ∧
      ∀ i x y, (∀ j, w j.val ≤ w i → e x j = e y j) → (A *ᵥ x) i = (A *ᵥ y) i := by
  obtain ⟨t,ht,hv⟩ := weighted_pivots (fun i => A i) w
  let L := (A.submatrix (fun i : ↥t => i.val) id).mulVecLin
  have h (i) (x y : J → ℝ) (hh : ∀ j : ↥t, w j.val ≤ w i → L x j = L y j) :
      (A *ᵥ x) i = (A *ᵥ y) i := by
    exact equal_on_span (fun j hj => hh ⟨j,hj.1⟩ hj.2) (hv i)
  have hL : Function.Injective L := by
    intro x y hxy
    exact ha (funext fun i => h i x y (fun j _ => congrFun hxy j))
  have hcard : Fintype.card ↥t ≤ Fintype.card J := by
    have hk : LinearIndependent ℝ (fun i : ↥t => A i.val) := ht.linearIndependent
    simpa only [Module.finrank_pi] using hk.fintype_card_le_finrank
  have hs : Function.Surjective L := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    rw [LinearMap.finrank_range_of_inj hL,Module.finrank_pi,Module.finrank_pi]
    exact hcard
  exact ⟨t,LinearEquiv.ofBijective L ⟨hL,hs⟩,fun _ _ => rfl,h⟩

theorem pivot_inverse {b : ℕ} {A : Matrix I J ℚ} (w : I → ℕ)
    (h : MatrixSize b A) (hi : Fintype.card I ≤ b) (ha : Function.Injective (realRows A).mulVec) :
    ∃ t : Finset I, ∃ M : Matrix J ↥t ℚ, MatrixSize (inverseCost b) M ∧
      (∀ x, realRows M *ᵥ (fun j => (realRows A *ᵥ x) j.val) = x) ∧
      (∀ x (j : ↥t), (realRows (A*M) *ᵥ x) j.val = x j) ∧
      ∀ i (j : ↥t), w i < w j.val → (A*M) i j = 0 := by
  obtain ⟨t,e,he,hp⟩ := pivot_basis (realRows A) w ha
  let Q : Matrix ↥t J ℚ := A.submatrix Subtype.val id
  have hQ : MatrixSize b Q := h.submatrix _ _
  obtain ⟨M,hn,hd,hm⟩ := matrix_inverse Q e (by rw [Fintype.card_coe]; exact (t.card_le_univ.trans hi))
    (fun i j => (hQ i j).1) (fun i j => (hQ i j).2) he
  have hm' (v) : realRows M *ᵥ v = e.symm v := funext fun j => (hm v j).symm
  have hx (v) : realRows (A*M) *ᵥ v = realRows A *ᵥ e.symm v := by
    rw [realRows_mul,← Matrix.mulVec_mulVec,hm']
  refine ⟨t,M,fun i j => ⟨hn i j,hd i j⟩,?_,?_,?_⟩
  · intro x
    rw [hm',show (fun j : ↥t => (realRows A *ᵥ x) j.val) = e x from (funext (he x)).symm,
      LinearEquiv.symm_apply_apply]
  · intro x j
    rw [hx,← he,LinearEquiv.apply_symm_apply]
  intro i j hij
  have hy : (realRows (A*M) *ᵥ Pi.single j 1) i = (realRows A *ᵥ 0) i := by
    rw [hx]
    apply hp
    intro l hl
    rw [LinearEquiv.apply_symm_apply,map_zero,Pi.single_eq_of_ne,Pi.zero_apply]
    exact fun hlj => (not_le.mpr hij) (hlj ▸ hl)
  rw [Matrix.mulVec_single_one,Matrix.mulVec_zero,Pi.zero_apply] at hy
  change ((A*M) i j:ℝ) = 0 at hy
  exact_mod_cast hy

end SarnakK.PrimeTransfer.MarkWave
