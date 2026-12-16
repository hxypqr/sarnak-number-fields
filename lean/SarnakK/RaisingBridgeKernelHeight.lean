module

public import SarnakK.RaisingBridgeKernelBounds

/-!
# Polynomial height on the kernel, without a denominator hypothesis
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


def heightFactor (ι : Type) [Fintype ι] (d : ℕ) := (integer_height ι d).choose

def heightThreshold (r s : ℕ) :=
  kernelOrder s + heightFactor (Fin r ⊕ Fin r) (kernelOrder s) +
    heightFactor (Fin r) (kernelOrder s)

variable {a}

theorem grid_input (hd : kernelOrder s ≤ D) {v : Space r}
    (hv : ∀ i, ∃ n : ℕ, n ≤ kernelOrder s ∧ v i = n) :
    a.IntegralPoint (a.coord.symm v) ∧ ∀ i, |a.coord (a.coord.symm v) i| ≤ D := by
  constructor
  · intro i
    obtain ⟨m,_,hm⟩ := hv i
    exact ⟨m,by simp [hm]⟩
  intro i
  obtain ⟨m,hle,hm⟩ := hv i
  rw [Equiv.apply_symm_apply,hm,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hle.trans hd

theorem Bounded.mul_height (h : a.Bounded n) (ha : a.Clear b)
    (ht : heightThreshold r s ≤ D) (i : Fin r) :
    PolySize (kernelOrder s) (D^(opExponent s n+1)) (a.mulPoly i) := by
  have h₁ : kernelOrder s ≤ D := by unfold heightThreshold at ht; omega
  have h₂ : heightFactor (Fin r ⊕ Fin r) (kernelOrder s) ≤ D := by
    unfold heightThreshold at ht; omega
  rw [pow_succ']
  refine PolySize.mono ?_ le_rfl (Nat.mul_le_mul_right _ h₂)
  refine (integer_height (Fin r ⊕ Fin r) (kernelOrder s)).choose_spec.2 _ (a.mulPoly_degree i)
    _ (one_le_pow₀ h.pos) ?_
  intro v hv
  let x := a.coord.symm (v ∘ Sum.inl)
  let y := a.coord.symm (v ∘ Sum.inr)
  obtain ⟨hx,hx'⟩ := grid_input (a := a) (v := v ∘ Sum.inl) h₁ (fun k => hv (Sum.inl k))
  obtain ⟨hy,hy'⟩ := grid_input (a := a) (v := v ∘ Sum.inr) h₁ (fun k => hv (Sum.inr k))
  obtain ⟨m,hm⟩ := a.mul_integral ha hx hy i
  have he : Sum.elim (a.coord x) (a.coord y) = v := by
    funext k
    cases k <;> simp [x,y]
  refine ⟨m,?_,?_⟩
  · exact (congrArg (fun z => (a.mulPoly i).eval₂ (algebraMap ℚ ℝ) z) he.symm).trans
      ((a.product x y i).symm.trans hm)
  rw [← hm,Nat.cast_pow]
  exact h.mul hx' hy' i

theorem Bounded.inv_height (h : a.Bounded n) (ha : a.Clear b)
    (ht : heightThreshold r s ≤ D) (i : Fin r) :
    PolySize (kernelOrder s) (D^(opExponent s n+1)) (a.invPoly i) := by
  have h₁ : kernelOrder s ≤ D := by unfold heightThreshold at ht; omega
  have h₂ : heightFactor (Fin r) (kernelOrder s) ≤ D := by unfold heightThreshold at ht; omega
  rw [pow_succ']
  refine PolySize.mono ?_ le_rfl (Nat.mul_le_mul_right _ h₂)
  refine (integer_height (Fin r) (kernelOrder s)).choose_spec.2 _ (a.invPoly_degree i)
    _ (one_le_pow₀ h.pos) ?_
  intro v hv
  obtain ⟨hx,hx'⟩ := grid_input (a := a) h₁ hv
  obtain ⟨m,hm⟩ := a.inv_integral ha hx i
  have he := a.inverse (a.coord.symm v) i
  rw [Equiv.apply_symm_apply] at he
  refine ⟨m,he.symm.trans hm,?_⟩
  rw [← hm,Nat.cast_pow]
  exact h.inv hx' i

end KernelChart
end SarnakK.PrimeTransfer
