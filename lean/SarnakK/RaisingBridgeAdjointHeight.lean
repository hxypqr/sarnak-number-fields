module

public import SarnakK.RaisingBridgeAdjoint

/-!
# Explicit height of the linear centrality equations

Conjugation by each lattice generator is integral on the lattice, so
a bounded grid of conjugates suffices to bound all its coefficients.
Clear each row independently, including the subtracted identity term.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open PowerPath MarkWave.Lifting

variable {p : Presentation} {M : Realization p} {s D r : ℕ}

namespace CentralDirections
open MvPolynomial Horizontal KernelGrowth


def gridOrder (s : ℕ) := pairExp s (pairExp s 1)
def rowOrder (r s : ℕ) :=
  (gridOrder s+1)*((kernelOrder s+1)^r)+(gridOrder s+1)+1

theorem generator_size (h : Good M s D) (j) :
    ‖M.law.coord (M.gen j)‖ ≤ (D:ℝ)^1 := by
  rw [h.size.gen,pow_one]
  refine le_trans ?_ h.one
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  by_cases hi : i = j <;> simp [hi]

theorem conjugate_bound (h : Good M s D) (j : Fin p.dim)
    {x : M.G} (hx : ‖M.law.coord x‖ ≤ D) :
    ‖M.law.coord (action M j x)‖ ≤ (D:ℝ)^gridOrder s := by
  rw [action_eq]
  exact h.product (h.product (generator_size h j) (by simpa using hx))
    (h.inverse (generator_size h j))

theorem polynomial_height (h : Good M s D) (hd : kernelOrder s ≤ D)
    (hc : (integer_height (Fin p.dim) (kernelOrder s)).choose ≤ D) (j i : Fin p.dim) :
    PolySize (kernelOrder s) (D^(gridOrder s+1)) (conjugate M j i) := by
  have hD : 1 ≤ D := le_trans (by decide) h.two
  rw [pow_succ']
  refine PolySize.mono ?_ le_rfl (Nat.mul_le_mul_right _ hc)
  refine (integer_height _ _).choose_spec.2 _ (degree j h.size i) _ (one_le_pow₀ hD) ?_
  intro v hv
  let x := M.law.coord.symm v
  have he : M.law.coord x = v := M.law.coord.apply_symm_apply _
  have hx : x ∈ M.lattice := by
    apply (h.size.integral _).mpr
    intro l
    obtain ⟨n,_,hn⟩ := hv l
    exact ⟨n,by simp [he,hn]⟩
  have hb : ‖M.law.coord x‖ ≤ D := by
    rw [he]
    apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
    intro l
    obtain ⟨n,hle,hn⟩ := hv l
    rw [hn,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hle.trans hd
  have hj : M.gen j ∈ M.lattice := by simpa using M.axis j 1
  have hi : action M j x ∈ M.lattice := by
    rw [action_eq]
    exact M.lattice.mul_mem (M.lattice.mul_mem hj hx) (M.lattice.inv_mem hj)
  obtain ⟨z,hz⟩ := (h.size.integral _).mp hi i
  refine ⟨z,?_,?_⟩
  · exact (congrArg (fun y => (conjugate M j i).eval₂ (algebraMap ℚ ℝ) y) he.symm).trans
      ((evaluate j h.size x i).symm.trans hz)
  rw [← hz,← Real.norm_eq_abs,Nat.cast_pow]
  exact (norm_le_pi_norm _ _).trans (conjugate_bound h j hb)

theorem row_height (h : Good M s D) (hd : kernelOrder s ≤ D)
    (hc : (integer_height (Fin p.dim) (kernelOrder s)).choose ≤ D)
    (k : Fin p.dim × Fin p.dim) :
    ∃ b : ℕ, 0 < b ∧ ∀ i, ∃ z : ℤ, z.natAbs ≤ D^rowOrder p.dim s ∧
      (z:ℝ) = b * entry M k i := by
  let P := conjugate M k.1 k.2
  let b := PolySize.denominator P
  have hD : 0 < D := le_trans (by decide) h.two
  have hP := polynomial_height h hd hc k.1 k.2
  have hb : b ≤ D^((gridOrder s+1) * (kernelOrder s+1)^p.dim) := by
    rw [pow_mul]
    simpa using hP.denominator_bound (pow_pos hD _)
  refine ⟨b,PolySize.denominator_pos _,?_⟩
  intro i
  obtain ⟨z,hz,he⟩ := hP.clear_coeff (Finsupp.single i 1)
  let δ : ℤ := if i = k.2 then b else 0
  refine ⟨z-δ,?_,?_⟩
  · have hδ : δ.natAbs ≤ b := by unfold δ; split <;> simp
    have hh : b ≤ b*D^(gridOrder s+1) := Nat.le_mul_of_pos_right _ (pow_pos hD _)
    refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add hz (hδ.trans hh)).trans ?_)
    rw [← two_mul]
    conv_rhs => rw [rowOrder,pow_succ',pow_add D _ (gridOrder s+1)]
    exact Nat.mul_le_mul h.two (Nat.mul_le_mul_right _ hb)
  rw [Int.cast_sub,he,entry,mul_sub]
  by_cases hi : i = k.2 <;> simp [δ,hi,b,P]

theorem integer_matrix (h : Good M s D) (hd : kernelOrder s ≤ D)
    (hc : (integer_height (Fin p.dim) (kernelOrder s)).choose ≤ D) :
    ∃ A : (Fin p.dim × Fin p.dim) → Fin p.dim → ℤ,
      (∀ k i, (A k i).natAbs ≤ D^rowOrder p.dim s) ∧ ∀ {x : M.G} (u : PowerFlow M x),
      (∀ y, Commute x y) ↔ ∀ k, ∑ i, (A k i:ℝ) * u.velocity i = 0 := by
  choose b hb hA using row_height h hd hc
  choose A hA' hA'' using hA
  refine ⟨A,hA',?_⟩
  intro x u
  rw [central_iff h.size u]
  apply forall_congr'
  intro k
  simp only [hA'',mul_assoc,← Finset.mul_sum]
  exact (mul_eq_zero_iff_left (Nat.cast_ne_zero.mpr (hb k).ne')).symm

end CentralDirections
end SarnakK.PrimeTransfer
