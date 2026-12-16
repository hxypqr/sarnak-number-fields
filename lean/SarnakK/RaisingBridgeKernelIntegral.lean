module

public import SarnakK.RaisingBridgeMixedMultiple
public import SarnakK.RaisingBridgeChainRealization

/-!
# An integral kernel chart by a single scalar rescaling

If b clears the multiplication law and c is the absolute pivot
coefficient, use scale b*c². All ambient coordinates are then
multiples of b*c, including the deleted coordinate. Consequently
the multiplication corrections have the full factor b*c².
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

namespace ChainGroup

variable {G : Type} [Group G] {r s D : ℕ} (A : ChainGroup G r s D)

theorem integral_of_mul
    (hm : ∀ x y, A.pointIntegral x → A.pointIntegral y → A.pointIntegral (x*y)) :
    A.Integral := by
  refine ⟨hm,?_⟩
  intro x hx i
  suffices step : ∀ k, ∀ i : Fin r, i.val = k → ∃ z : ℤ, A.coord (x⁻¹) i = z from
    step _ i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i hi
    subst k
    let y := A.coord.symm (fun j => if j < i then A.coord (x⁻¹) j else 0)
    have hy : A.pointIntegral y := by
      intro j
      unfold y
      rw [Equiv.apply_symm_apply]
      by_cases hj : j < i
      · rw [ite_eq_left hj]
        exact ih _ hj j rfl
      rw [ite_eq_right hj]; exact ⟨0,Int.cast_zero.symm⟩
    obtain ⟨z,hz⟩ := hm x y hx hy i
    have he := A.chain.product (x := x) (a := x) (y := x⁻¹) (b := y) i
      (fun _ _ => rfl) (fun j hj => by simp [y,hj])
    have hi : A.coord y i = 0 := by simp [y]
    rw [mul_inv_cancel,A.chain.zero,Pi.zero_apply,hz,sub_self,add_zero,hi,sub_zero] at he
    exact ⟨-z,by rw [Int.cast_neg]; linarith⟩

end ChainGroup

theorem IntegerMultiple.divide {x : ℝ} {m : ℕ} {z : ℤ} (hz : z ≠ 0)
    (hx : IntegerMultiple (m*z.natAbs) x) : IntegerMultiple m (x/(z:ℝ)) := by
  obtain ⟨u,rfl⟩ := hx
  have hz' : (z:ℝ) ≠ 0 := by exact_mod_cast hz
  have ha : (z.natAbs:ℝ) = |(z:ℝ)| := by simp
  rw [Nat.cast_mul,ha]
  rcases lt_or_gt_of_ne hz with h|h
  · refine ⟨-u,?_⟩
    rw [abs_of_neg (by exact_mod_cast h : (z:ℝ) < 0),Int.cast_neg]
    field_simp
  refine ⟨u,?_⟩
  rw [abs_of_pos (by exact_mod_cast h : 0 < (z:ℝ))]
  field_simp

namespace KernelChart

variable {p : Presentation} {M : Realization p} {s D r b : ℕ}
    {w : HorizontalForm M s D} {j : Fin p.dim}
    (a : KernelChart w j r)

def IntegralPoint (x : ↥w.kernel) := ∀ i, ∃ n : ℤ, a.coord x i = n

theorem integral_keep {x : ↥w.kernel} (hx : a.IntegralPoint x) (i : Fin r) :
    IntegerMultiple a.scale (M.law.coord x.val (a.indices.keep i)) := by
  obtain ⟨n,hn⟩ := hx i
  exact ⟨n,by rw [a.coord_val,hn]⟩

theorem ambient_multiple {m : ℕ} (he : a.scale = m*(w.coefficient j).natAbs)
    {x : ↥w.kernel} (hx : a.IntegralPoint x) (i : Fin p.dim) :
    IntegerMultiple m (M.law.coord x.val i) := by
  refine a.indices.cases (P := fun i => IntegerMultiple m (M.law.coord x.val i)) ?_ ?_ i
  · have hv : ∀ l, IntegerMultiple a.scale (a.padded (a.coord x) l) := by
      intro l
      refine a.indices.cases (P := fun t => IntegerMultiple a.scale (a.padded (a.coord x) t))
        ?_ ?_ l
      · rw [padded,a.indices.pad_skip]
        exact IntegerMultiple.zero _
      intro k
      rw [padded,a.indices.pad_keep]
      obtain ⟨n,hn⟩ := hx k
      exact ⟨n,by rw [hn]⟩
    have hd := IntegerMultiple.difference w.P hv
    have hz := w.value_one
    rw [HorizontalForm.value,HorizontalForm.realPoly,MvPolynomial.eval_map,a.size.identity] at hz
    rw [hz,sub_zero,he] at hd
    have hval : M.law.coord x.val = a.insert (a.coord x) :=
      (congrArg (fun t : ↥w.kernel => M.law.coord t.val) (a.coord.symm_apply_apply x).symm).trans
        (a.realize_coord _)
    rw [hval,a.insert_skip,HorizontalForm.realPoly,MvPolynomial.eval_map]
    exact IntegerMultiple.divide a.pivot.active hd.neg
  intro k
  exact (a.integral_keep hx k).weaken (he.symm ▸ dvd_mul_right _ _)

def Clear (a : KernelChart w j r) (b : ℕ) : Prop :=
  a.scale = b*(w.coefficient j).natAbs*(w.coefficient j).natAbs ∧
    ∀ i, ∀ u ∈ (M.law.mulPoly i).support, ((M.law.mulPoly i).coeff u).den ∣ b

theorem ambient_integral (ha : a.Clear b) {x : ↥w.kernel} (hx : a.IntegralPoint x) :
    x.val ∈ M.lattice := by
  apply (a.size.integral _).mpr
  intro i
  obtain ⟨n,hn⟩ := (a.ambient_multiple ha.1 hx i).plain
  exact ⟨n,by simpa using hn⟩

theorem mul_integral (ha : a.Clear b) {x y : ↥w.kernel}
    (hx : a.IntegralPoint x) (hy : a.IntegralPoint y) : a.IntegralPoint (x*y) := by
  intro i
  have hdiv : b*a.scale ∣ (b*(w.coefficient j).natAbs)^2 := by
    rw [ha.1,show (b*(w.coefficient j).natAbs)^2 =
      b*(b*(w.coefficient j).natAbs*(w.coefficient j).natAbs) by ring]
  have hh := IntegerMultiple.correction a.size ha.2 hdiv
    (a.ambient_multiple ha.1 hx) (a.ambient_multiple ha.1 hy) (a.indices.keep i)
  have ht := (hh.add (a.integral_keep hy i)).add (a.integral_keep hx i)
  rw [sub_add_cancel,sub_add_cancel] at ht
  obtain ⟨n,hn⟩ := ht
  have he := a.coord_val (x*y) i
  exact ⟨n,mul_left_cancel₀ (Nat.cast_ne_zero.mpr a.pos.ne') (he.symm.trans hn)⟩

end KernelChart
end SarnakK.PrimeTransfer
