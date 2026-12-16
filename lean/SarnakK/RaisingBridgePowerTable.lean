module

public import SarnakK.RaisingBridgeAdjointHeight

/-!
# Bounded tables of logarithms and powers of integral elements

An integer sample of a power curve lies in the lattice. A fixed-degree
interpolation therefore bounds the denominator of every velocity and
the growth of every integer power needed for the lifting argument.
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


namespace PowerFlow
open KernelGrowth MvPolynomial

variable {x : M.G} {u : PowerFlow M x}

structure Table (u : PowerFlow M x) (s D : ℕ) where
  P : Fin p.dim → MvPolynomial Unit ℚ
  size : ∀ i, PolySize s (D^(curveHeight s + 1)) (P i)
  eval : ∀ t i, M.law.coord (u.z t) i = (P i).eval₂ (algebraMap ℚ ℝ) (fun _ => t)

theorem table (u : PowerFlow M x) (h : Good M s D)
    (hc : (integer_height Unit s).choose ≤ D)
    (hi : x ∈ M.lattice) (hx : ‖M.law.coord x‖ ≤ D) : Nonempty (u.Table s D) := by
  have hd : 0 < D := le_trans (by decide) h.two
  have hg (i : Fin p.dim) (v : Unit → ℝ) (hv : ∀ j, ∃ n : ℕ, n ≤ s ∧ v j = n) :
      ∃ z : ℤ, eval v (unitPoly (u.P i)) = z ∧ |(z:ℝ)| ≤ (↑(D^curveHeight s):ℝ) := by
    obtain ⟨n,hn,he⟩ := hv ()
    have he' : v = fun _ => (n:ℝ) := by funext j; cases j; exact he
    obtain ⟨z,hz⟩ := (h.size.integral _).mp (M.lattice.pow_mem hi n) i
    rw [he',unitPoly_eval,← u.coord,u.nat]
    refine ⟨z,hz,?_⟩
    rw [← hz,← Real.norm_eq_abs,Nat.cast_pow]
    exact (norm_le_pi_norm _ _).trans (h.power_size hx hn)
  choose Q hQ he using fun i => integer_grid_rational Unit s _
    ((unitPoly_degree _).trans ((u.degree i).trans (h.size.weight i)))
    (D^curveHeight s) (one_le_pow₀ hd) (hg i)
  refine ⟨Q,fun i => (hQ i).mono le_rfl ?_,?_⟩
  · rw [pow_succ']
    exact Nat.mul_le_mul_right _ hc
  intro t i
  rw [← he,unitPoly_eval,u.coord]

namespace Table

theorem velocity (q : u.Table s D) (i : Fin p.dim) :
    ∃ b : ℕ, 0 < b ∧ b ≤ D^(curveHeight s+1) ∧ ∃ a : ℤ, a.natAbs ≤ D^(curveHeight s+1) ∧
      (b:ℝ)*u.velocity i = a := by
  let m := Finsupp.single () 1
  let r := (q.P i).coeff m
  have hp : u.P i = specialize (algebraMap ℚ ℝ) (q.P i) (fun _ => Polynomial.X) := by
    apply on_naturals
    intro n
    rw [← u.coord,q.eval,eval_specialize]
    simp only [Polynomial.eval_X]
  have he : u.velocity i = algebraMap ℚ ℝ r := by
    rw [PowerFlow.velocity,hp,first_coeff _ _ _ (by simp)]
    simp [r,m]
  refine ⟨r.den,r.den_pos,(q.size i).den _,r.num,(q.size i).num _,?_⟩
  rw [he]
  simpa only [map_mul,map_natCast,map_intCast] using congrArg (algebraMap ℚ ℝ) r.den_mul_eq_num

def growth (s k : ℕ) := 1+(curveHeight s+1)+k*s

theorem bound (q : u.Table s D) (h : Good M s D) {t : ℝ} {k : ℕ} (ht : |t| ≤ (D:ℝ)^k) :
    ‖M.law.coord (u.z t)‖ ≤ (D:ℝ)^growth s k := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,q.eval]
  refine ((q.size i).eval_bound (one_le_pow₀ h.one) (fun _ => ht)).trans ?_
  rw [Fintype.card_unit,pow_one,Nat.cast_pow,growth,pow_add (D:ℝ) _ (k*s),pow_mul,
    pow_add (D:ℝ) 1,pow_one,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.degree) (by positivity)

theorem integer (q : u.Table s D) (h : Good M s D) {t : ℤ} {k : ℕ} (ht : t.natAbs ≤ D^k) :
    ‖M.law.coord (x^t)‖ ≤ (D:ℝ)^growth s k := by
  rw [← u.int]
  apply q.bound h
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast ht

end Table
end PowerFlow
end SarnakK.PrimeTransfer
