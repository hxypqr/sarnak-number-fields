module

public import SarnakK.RaisingBridgeKernelLaw
public import SarnakK.RaisingBridgeIntegerHeight

/-!
# Uniform bounds on coordinate changes and group operations in the kernel
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open MvPolynomial

namespace KernelChart

variable {p : Presentation} {M : Realization p} {s D r b n : ℕ}
    {w : HorizontalForm M s D} {j : Fin p.dim}
    (a : KernelChart w j r)


def group {T : ℕ} (hm : ∀ i, PolySize (kernelOrder s) T (a.mulPoly i))
    (hi : ∀ i, PolySize (kernelOrder s) T (a.invPoly i)) :
    ChainGroup ↥w.kernel r (kernelOrder s) T where
  coord := a.coord
  chain := a.chain
  positive := by unfold kernelOrder; positivity
  mul := a.mulPoly
  inv := a.invPoly
  mulBound := hm
  invBound := hi
  product := a.product
  inverse := a.inverse

theorem inv_integral (ha : a.Clear b) {x : ↥w.kernel} (hx : a.IntegralPoint x) :
    a.IntegralPoint x⁻¹ := by
  choose f hf using fun i => PolySize.bound (a.mulPoly i)
  choose g hg using fun i => PolySize.bound (a.invPoly i)
  let T := Finset.univ.sup f + Finset.univ.sup g
  have hm (i) : PolySize (kernelOrder s) T (a.mulPoly i) := by
    have h : f i ≤ T := (Finset.le_sup (f := f) (Finset.mem_univ i)).trans (Nat.le_add_right _ _)
    exact ⟨a.mulPoly_degree _,fun m => ((hf i).num m).trans h,fun m => ((hf i).den m).trans h⟩
  have hi (i) : PolySize (kernelOrder s) T (a.invPoly i) := by
    have h : g i ≤ T := (Finset.le_sup (f := g) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
    exact ⟨a.invPoly_degree _,fun m => ((hg i).num m).trans h,fun m => ((hg i).den m).trans h⟩
  have h := (a.group hm hi).integral_of_mul (fun _ _ => a.mul_integral ha)
  exact h.2 x hx

structure Bounded (n : ℕ) : Prop where
  pos : 1 ≤ D
  small : (s+1)^(p.dim+p.dim) ≤ D
  scale : a.scale ≤ D^n

def insertExponent (s n : ℕ) := 2 + (n+1)*(s+1)
def opExponent (s n : ℕ) := 2 + insertExponent s n * s

variable {a}

namespace Bounded

variable (h : a.Bounded n)

include h

theorem one : 1 ≤ (D:ℝ) := by exact_mod_cast h.pos

theorem card : (s+1:ℝ)^p.dim ≤ D := by
  exact_mod_cast (Nat.pow_le_pow_right (Nat.succ_pos s) (Nat.le_add_right p.dim p.dim)).trans h.small

theorem padded {x : Space r} (hx : ∀ i, |x i| ≤ D) (i : Fin p.dim) :
    |a.padded x i| ≤ (D:ℝ)^(n+1) := by
  refine a.indices.cases (P := fun l => |a.padded x l| ≤ (D:ℝ)^(n+1)) ?_ ?_ i
  · rw [KernelChart.padded,a.indices.pad_skip,abs_zero]; positivity
  intro k
  rw [KernelChart.padded,a.indices.pad_keep,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _),pow_succ]
  exact mul_le_mul (by exact_mod_cast h.scale) (hx k) (abs_nonneg _) (by positivity)

theorem insert_bound {x : Space r} (hx : ∀ i, |x i| ≤ D) (i : Fin p.dim) :
    |a.insert x i| ≤ (D:ℝ)^(insertExponent s n) := by
  by_cases hi : i = j
  · have hc : 1 ≤ |(w.coefficient j:ℝ)| := by
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      exact_mod_cast Int.natAbs_pos.mpr a.pivot.active
    rw [hi,a.insert_skip,abs_div,abs_neg]
    refine (div_le_self (abs_nonneg _) hc).trans
      ((w.eval_bound (one_le_pow₀ h.one) (h.padded hx)).trans ?_)
    rw [insertExponent,pow_add (D:ℝ) 2,pow_two,mul_assoc,pow_mul]
    exact mul_le_mul h.card (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_pow₀ h.one) (Nat.le_succ s)) (by positivity))
      (by positivity) (by positivity)
  rw [insert,Function.update_of_ne hi]
  exact (h.padded hx _).trans (pow_le_pow_right₀ h.one
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos s)).trans (Nat.le_add_left _ _)))

theorem ambient {x : ↥w.kernel} (hx : ∀ i, |a.coord x i| ≤ D) (i : Fin p.dim) :
    |M.law.coord x.val i| ≤ (D:ℝ)^(insertExponent s n) := by
  rw [← a.insert_coord]
  exact h.insert_bound hx i

omit h in
theorem reduce (a : KernelChart w j r) {x : ↥w.kernel} (i : Fin r)
    (hx : |M.law.coord x.val (a.indices.keep i)| ≤ (D:ℝ)^(opExponent s n)) :
    |a.coord x i| ≤ (D:ℝ)^(opExponent s n) := by
  change |M.law.coord x.val (a.indices.keep i) / a.scale| ≤ _
  rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ (a.scale:ℝ) by positivity)]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast a.pos)).trans hx

theorem mul {x y : ↥w.kernel} (hx : ∀ i, |a.coord x i| ≤ D)
    (hy : ∀ i, |a.coord y i| ≤ D) (i : Fin r) :
    |a.coord (x*y) i| ≤ (D:ℝ)^(opExponent s n) := by
  apply reduce a
  change |M.law.coord (x.val*y.val) _| ≤ _
  rw [M.law.mulLaw]
  have hv : ∀ k, |Sum.elim (M.law.coord x.val) (M.law.coord y.val) k| ≤
      (D:ℝ)^(insertExponent s n) := by
    rintro (k|k)
    · exact h.ambient hx k
    exact h.ambient hy k
  refine ((a.size.mul _).eval_bound (one_le_pow₀ h.one) hv).trans ?_
  rw [Fintype.card_sum,Fintype.card_fin,opExponent,pow_add (D:ℝ) 2,pow_two,
    mul_assoc (D:ℝ),pow_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.small) (by positivity)

theorem inv {x : ↥w.kernel} (hx : ∀ i, |a.coord x i| ≤ D) (i : Fin r) :
    |a.coord x⁻¹ i| ≤ (D:ℝ)^(opExponent s n) := by
  apply reduce a
  change |M.law.coord x.val⁻¹ _| ≤ _
  rw [M.law.invLaw]
  refine ((a.size.inv _).eval_bound (one_le_pow₀ h.one) (h.ambient hx)).trans ?_
  rw [Fintype.card_fin,opExponent,pow_add (D:ℝ) 2,pow_two,mul_assoc (D:ℝ),pow_mul]
  exact mul_le_mul_of_nonneg_right h.card (by positivity)

end Bounded
end KernelChart
end SarnakK.PrimeTransfer
