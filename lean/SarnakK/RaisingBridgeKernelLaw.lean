module

public import SarnakK.RaisingBridgeKernelScale
public import SarnakK.RaisingBridgeRescale

/-!
# Explicit rational polynomial group laws on the horizontal kernel
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open MvPolynomial Horizontal

theorem rational_substitute {ι κ : Type} (f : ι → MvPolynomial κ ℚ)
    (P : MvPolynomial ι ℚ) (x : κ → ℝ) :
    (bind₁ f P).eval₂ (algebraMap ℚ ℝ) x =
      P.eval₂ (algebraMap ℚ ℝ) (fun i => (f i).eval₂ (algebraMap ℚ ℝ) x) := by
  simpa only [aeval_def] using aeval_bind₁ x f P

def kernelOrder (s : ℕ) := (s+1)*(s+1)

namespace KernelChart

variable {p : Presentation} {M : Realization p} {s D r : ℕ}
    {w : HorizontalForm M s D} {j : Fin p.dim}
    (a : KernelChart w j r)

def padPoly := a.indices.pad (fun i => C (a.scale:ℚ) * X i : Fin r → MvPolynomial (Fin r) ℚ)

def insertPoly := Function.update a.padPoly j
  (C (-(w.coefficient j:ℚ)⁻¹) *
    bind₁ a.padPoly (MvPolynomial.map (Int.castRingHom ℚ) w.P))

theorem padPoly_degree (i : Fin p.dim) : (a.padPoly i).totalDegree ≤ 1 := by
  refine a.indices.cases (P := fun i => (a.padPoly i).totalDegree ≤ 1) ?_ ?_ i
  · rw [padPoly,a.indices.pad_skip]; simp
  intro k
  rw [padPoly,a.indices.pad_keep]
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])

theorem padPoly_eval (x : Space r) :
    (fun i => (a.padPoly i).eval₂ (algebraMap ℚ ℝ) x) = a.padded x := by
  funext i
  unfold padded padPoly OmitAxis.pad
  split <;> simp [eval₂_mul,eval₂_X]

theorem insertPoly_degree (i : Fin p.dim) : (a.insertPoly i).totalDegree ≤ s+1 := by
  by_cases hi : i = j
  · have hd : (MvPolynomial.map (Int.castRingHom ℚ) w.P).totalDegree ≤ s :=
      Finset.sup_le fun _ hm =>
        (le_totalDegree (support_map_subset (Int.castRingHom ℚ) w.P hm)).trans w.degree
    rw [insertPoly,hi,Function.update_self]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact (substitution_degree _ a.padPoly_degree _).trans
      (by rw [mul_one]; exact hd.trans (Nat.le_succ _))
  rw [insertPoly,Function.update_of_ne hi]
  exact (a.padPoly_degree _).trans (Nat.succ_pos _)

theorem insertPoly_eval (x : Space r) (i : Fin p.dim) :
    (a.insertPoly i).eval₂ (algebraMap ℚ ℝ) x = a.insert x i := by
  by_cases hi : i = j
  · rw [hi,insertPoly,Function.update_self,eval₂_mul,eval₂_C,rational_substitute,
      a.padPoly_eval,eval₂_map,a.insert_skip,HorizontalForm.realPoly,eval_map]
    have he : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by ext z; simp
    rw [he,map_neg,map_inv₀,map_intCast]
    ring
  rw [insertPoly,insert,Function.update_of_ne hi,Function.update_of_ne hi]
  exact congrFun (a.padPoly_eval x) i

def jointPoly : Fin p.dim ⊕ Fin p.dim → MvPolynomial (Fin r ⊕ Fin r) ℚ :=
  Sum.elim (fun i => rename Sum.inl (a.insertPoly i)) (fun i => rename Sum.inr (a.insertPoly i))

theorem jointPoly_degree (i) : (a.jointPoly i).totalDegree ≤ s+1 := by
  rcases i with i|i <;> exact (totalDegree_rename_le _ _).trans (a.insertPoly_degree i)

def mulPoly (i : Fin r) :=
  C (a.scale:ℚ)⁻¹ * bind₁ a.jointPoly (M.law.mulPoly (a.indices.keep i))

def invPoly (i : Fin r) :=
  C (a.scale:ℚ)⁻¹ * bind₁ a.insertPoly (M.law.invPoly (a.indices.keep i))

theorem mulPoly_degree (i) : (a.mulPoly i).totalDegree ≤ kernelOrder s := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact (substitution_degree _ a.jointPoly_degree _).trans
    (Nat.mul_le_mul_right _ ((a.size.mul _).degree.trans (Nat.le_succ _)))

theorem invPoly_degree (i) : (a.invPoly i).totalDegree ≤ kernelOrder s := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact (substitution_degree _ a.insertPoly_degree _).trans
    (Nat.mul_le_mul_right _ ((a.size.inv _).degree.trans (Nat.le_succ _)))

theorem insert_coord (x : ↥w.kernel) : a.insert (a.coord x) = M.law.coord x.val := by
  rw [← a.realize_coord]
  have he : a.realize (a.coord x) = x := a.coord.symm_apply_apply x
  rw [he]

theorem joint_eval (x y : ↥w.kernel) :
    (fun i => (a.jointPoly i).eval₂ (algebraMap ℚ ℝ) (Sum.elim (a.coord x) (a.coord y))) =
      Sum.elim (M.law.coord x.val) (M.law.coord y.val) := by
  funext i
  rcases i with i|i
  · rw [jointPoly,Sum.elim_inl,eval₂_rename]
    exact (a.insertPoly_eval (a.coord x) _).trans (congrFun (a.insert_coord x) i)
  rw [jointPoly,Sum.elim_inr,eval₂_rename]
  exact (a.insertPoly_eval (a.coord y) _).trans (congrFun (a.insert_coord y) i)

theorem product (x y : ↥w.kernel) (i : Fin r) :
    a.coord (x*y) i = (a.mulPoly i).eval₂ (algebraMap ℚ ℝ) (Sum.elim (a.coord x) (a.coord y)) := by
  rw [mulPoly,eval₂_mul,eval₂_C,rational_substitute,a.joint_eval,← M.law.mulLaw,
    map_inv₀,map_natCast,inv_mul_eq_div]
  rfl

theorem inverse (x : ↥w.kernel) (i : Fin r) :
    a.coord (x⁻¹) i = (a.invPoly i).eval₂ (algebraMap ℚ ℝ) (a.coord x) := by
  have he : (fun k => (a.insertPoly k).eval₂ (algebraMap ℚ ℝ) (a.coord x)) =
      M.law.coord x.val := (funext (a.insertPoly_eval (a.coord x))).trans (a.insert_coord _)
  rw [invPoly,eval₂_mul,eval₂_C,rational_substitute,he,← M.law.invLaw,
    map_inv₀,map_natCast,inv_mul_eq_div]
  rfl

end KernelChart
end SarnakK.PrimeTransfer
