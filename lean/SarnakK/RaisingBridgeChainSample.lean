module

public import SarnakK.RaisingBridgeKernelHeight

/-!
# Recovering explicit integral models from bounded multiplication tables

Only the forward multiplication needs an integrality proof. Triangularity
then gives inverse integrality, so both heights can be read off from
finite grids.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open MvPolynomial

namespace ChainLaw

variable {G : Type} [Group G] {r s D R : ℕ} {Y : G ≃ Space r}

def IntegralAt (Y : G ≃ Space r) (x : G) := ∀ i, ∃ n : ℤ, Y x i = n

def Closed (Y : G ≃ Space r) := ∀ x y, IntegralAt Y x → IntegralAt Y y → IntegralAt Y (x*y)

theorem Closed.inverse (hm : Closed Y) (h : ChainLaw Y) {x : G} (hx : IntegralAt Y x) :
    IntegralAt Y x⁻¹ := by
  intro i
  suffices step : ∀ k, ∀ i : Fin r, i.val = k → ∃ z : ℤ, Y (x⁻¹) i = z from
    step _ i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i hi
    subst k
    let y := Y.symm (fun j => if j < i then Y (x⁻¹) j else 0)
    have hy : IntegralAt Y y := by
      intro j
      unfold y
      rw [Equiv.apply_symm_apply]
      by_cases hj : j < i
      · rw [ite_eq_left hj]
        exact ih _ hj j rfl
      rw [ite_eq_right hj]; exact ⟨0,Int.cast_zero.symm⟩
    obtain ⟨z,hz⟩ := hm x y hx hy i
    have he := h.product (x := x) (a := x) (y := x⁻¹) (b := y) i
      (fun _ _ => rfl) (fun j hj => by simp [y,hj])
    have hi : Y y i = 0 := by simp [y]
    rw [mul_inv_cancel,h.zero,Pi.zero_apply,hz,sub_self,add_zero,hi,sub_zero] at he
    exact ⟨-z,by rw [Int.cast_neg]; linarith⟩

omit [Group G] in
theorem grid (Y : G ≃ Space r) {v : Space r} (hv : ∀ i, ∃ n : ℕ, n ≤ s ∧ v i = n) :
    IntegralAt Y (Y.symm v) ∧ ‖Y (Y.symm v)‖ ≤ s := by
  constructor
  · intro i
    obtain ⟨m,_,hm⟩ := hv i
    exact ⟨m,by simp [hm]⟩
  rw [Equiv.apply_symm_apply]
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro i
  obtain ⟨m,hle,hm⟩ := hv i
  rw [hm,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hle

def gridFactor (r s : ℕ) :=
  (integer_height (Fin r ⊕ Fin r) s).choose + (integer_height (Fin r) s).choose

theorem Closed.mul_height (hm : Closed Y)
    (hb : ∀ x y, ‖Y x‖ ≤ s → ‖Y y‖ ≤ s → ∀ i, |Y (x*y) i| ≤ R)
    (hR : 1 ≤ R) (ht : gridFactor r s * R ≤ D)
    (i : Fin r) (P : MvPolynomial (Fin r ⊕ Fin r) ℚ) (hP : P.totalDegree ≤ s)
    (he : ∀ x y, Y (x*y) i = P.eval₂ (algebraMap ℚ ℝ) (Sum.elim (Y x) (Y y))) :
    PolySize s D P := by
  refine PolySize.mono ?_ le_rfl ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans ht)
  refine (integer_height (Fin r ⊕ Fin r) s).choose_spec.2 _ hP R hR ?_
  intro v hv
  let x := Y.symm (v ∘ Sum.inl)
  let y := Y.symm (v ∘ Sum.inr)
  obtain ⟨hx,hx'⟩ := grid Y (v := v ∘ Sum.inl) (fun k => hv (Sum.inl k))
  obtain ⟨hy,hy'⟩ := grid Y (v := v ∘ Sum.inr) (fun k => hv (Sum.inr k))
  obtain ⟨m,hm'⟩ := hm x y hx hy i
  have hv' : Sum.elim (Y x) (Y y) = v := by funext k; cases k <;> simp [x,y]
  refine ⟨m,?_,by rw [← hm']; exact hb x y hx' hy' i⟩
  exact (congrArg (fun z => P.eval₂ (algebraMap ℚ ℝ) z) hv'.symm).trans ((he x y).symm.trans hm')

theorem Closed.inv_height (hm : Closed Y) (h : ChainLaw Y)
    (hb : ∀ x, ‖Y x‖ ≤ s → ∀ i, |Y x⁻¹ i| ≤ R)
    (hR : 1 ≤ R) (ht : gridFactor r s * R ≤ D)
    (i : Fin r) (P : MvPolynomial (Fin r) ℚ) (hP : P.totalDegree ≤ s)
    (he : ∀ x, Y x⁻¹ i = P.eval₂ (algebraMap ℚ ℝ) (Y x)) :
    PolySize s D P := by
  refine PolySize.mono ?_ le_rfl ((Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans ht)
  refine (integer_height (Fin r) s).choose_spec.2 _ hP R hR ?_
  intro v hv
  obtain ⟨hx,hx'⟩ := grid Y hv
  obtain ⟨m,hm'⟩ := hm.inverse h hx i
  have he' := he (Y.symm v)
  rw [Equiv.apply_symm_apply] at he'
  exact ⟨m,he'.symm.trans hm',by rw [← hm']; exact hb _ hx' i⟩

end ChainLaw
end SarnakK.PrimeTransfer
