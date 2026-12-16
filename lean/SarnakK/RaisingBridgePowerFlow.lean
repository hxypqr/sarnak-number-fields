module

public import SarnakK.RaisingBridgePowerSum
public import SarnakK.MarkWaveCentralQuotient

/-!
# Real powers of an arbitrary group element

A polynomial extension from the integers is unique. Its degree in each
coordinate is bounded by the weight of that coordinate, and commuting
integer generators give commuting real flows.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open PowerPath Polynomial MarkWave.Lifting

variable {p : Presentation} {M : Realization p} {s D : ℕ}

structure PowerFlow (M : Realization p) (x : M.G) where
  P : Fin p.dim → Polynomial ℝ
  powers : ∀ n : ℤ, ∀ i, M.law.coord (x^n) i = (P i).eval (n:ℝ)

namespace PowerFlow

def ofPoint (h : NilSize M s D) (x : M.G) : PowerFlow M x where
  P := (h.chain.powers M.law.mulPoly M.law.mulLaw x).choose
  powers := (h.chain.powers M.law.mulPoly M.law.mulLaw x).choose_spec

variable {x₀ : M.G} (u : PowerFlow M x₀)

def z (t : ℝ) := M.law.coord.symm fun i => (u.P i).eval t

theorem coord (t : ℝ) (i : Fin p.dim) :
    M.law.coord (u.z t) i = (u.P i).eval t := by rw [z,Equiv.apply_symm_apply]

theorem int (n : ℤ) : u.z n = x₀^n := by
  apply M.law.coord.injective
  funext i
  rw [u.coord,u.powers]

theorem nat (n : ℕ) : u.z n = x₀^n := by simpa using u.int n

theorem zero : u.z 0 = 1 := by simpa using u.nat 0

theorem one : u.z 1 = x₀ := by simpa using u.nat 1

theorem degree (i : Fin p.dim) :
    (u.P i).natDegree ≤ M.law.weight i := by
  suffices hs : ∀ k, ∀ i, M.law.weight i = k →
      (u.P i).natDegree ≤ k from hs _ i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i hk
    subst k
    let g := u.P
    let R (x : M.G) := specialize (algebraMap ℚ ℝ) (M.law.mulPoly i)
      (Sum.elim g (C ∘ M.law.coord x))
    have hr (n : ℕ) (x : M.G) :
        (R x).eval (n:ℝ) = M.law.coord (x₀ ^ n * x) i := by
      rw [M.law.mulLaw,← u.nat n]
      unfold R
      rw [eval_specialize]
      congr 1
      funext u
      cases u <;> simp [g,u.coord]
    have hdeg : (R (x₀) - R 1).natDegree < M.law.weight i :=
      mixed_degree M.law.positive (M.law.positive i) _ (M.law.mulDegree i)
        g (fun l hl => ih (M.law.weight l) hl l rfl) _ _
    apply difference_degree hdeg
    intro n
    rw [eval_sub,hr,hr,mul_one,← pow_succ,← u.nat (n+1),← u.nat n,
      u.coord,u.coord,Nat.cast_add,Nat.cast_one]

theorem add (x y : ℝ) : u.z (x+y) = u.z x * u.z y := by
  let g := u.P
  let W (t : ℝ) (i : Fin p.dim) := C (M.law.coord (u.z t) i)
  let R (i : Fin p.dim) (a b : Fin p.dim → Polynomial ℝ) :=
    specialize (algebraMap ℚ ℝ) (M.law.mulPoly i) (Sum.elim a b)
  have hL (x t : ℝ) (i) : (R i (W x) g).eval t = M.law.coord (u.z x * u.z t) i := by
    rw [M.law.mulLaw]
    unfold R
    rw [eval_specialize]
    congr 1
    funext u
    cases u <;> simp [W,g,u.coord]
  have hR (y t : ℝ) (i) : (R i g (W y)).eval t = M.law.coord (u.z t * u.z y) i := by
    rw [M.law.mulLaw]
    unfold R
    rw [eval_specialize]
    congr 1
    funext u
    cases u <;> simp [W,g,u.coord]
  have hl (n : ℕ) (i) : (g i).comp (C (n:ℝ)+X) = R i (W n) g := by
    apply on_naturals
    intro m
    rw [eval_comp,eval_add,eval_C,eval_X,hL,u.nat n,u.nat m,← pow_add,
      ← u.nat (n+m),u.coord,Nat.cast_add]
  have hr (i) : (g i).comp (X+C y) = R i g (W y) := by
    apply on_naturals
    intro n
    rw [eval_comp,eval_add,eval_X,eval_C,hR,← hL,← hl,eval_comp,eval_add,eval_C,eval_X]
  apply M.law.coord.injective
  funext i
  simpa only [eval_comp,eval_add,eval_X,eval_C,hR,u.coord,g] using
    congrArg (eval x) (hr i)


theorem neg (t : ℝ) : u.z (-t) = (u.z t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one,← u.add,neg_add_cancel,u.zero]

theorem commute {y : M.G} (hy : Commute x₀ y) (t : ℝ) : Commute (u.z t) y := by
  let W := C ∘ M.law.coord y
  let R (i : Fin p.dim) (a b : Fin p.dim → Polynomial ℝ) :=
    specialize (algebraMap ℚ ℝ) (M.law.mulPoly i) (Sum.elim a b)
  have hl (t : ℝ) (i) : (R i u.P W).eval t = M.law.coord (u.z t*y) i := by
    rw [M.law.mulLaw]
    unfold R
    rw [eval_specialize]
    congr 1
    funext k
    cases k <;> simp [W,u.coord]
  have hr (t : ℝ) (i) : (R i W u.P).eval t = M.law.coord (y*u.z t) i := by
    rw [M.law.mulLaw]
    unfold R
    rw [eval_specialize]
    congr 1
    funext k
    cases k <;> simp [W,u.coord]
  have he (i) : R i u.P W = R i W u.P := by
    apply on_naturals
    intro n
    rw [hl,hr,u.nat,(hy.pow_left n).eq]
  show u.z t * y = y * u.z t
  apply M.law.coord.injective
  funext i
  rw [← hl,← hr,he]

theorem integral (h : x₀ ∈ M.lattice) (n : ℤ) : u.z n ∈ M.lattice := by
  rw [u.int]
  exact M.lattice.zpow_mem h n

def central (h : x₀ ∈ M.lattice) (hc : ∀ y, Commute x₀ y) : CentralLine M.lattice where
  z := u.z
  zero := u.zero
  add := u.add
  central t y := (u.commute (hc y) t).eq
  integral := u.integral h

end PowerFlow
end SarnakK.PrimeTransfer
