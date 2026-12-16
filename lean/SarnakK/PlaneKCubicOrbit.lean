module

public import SarnakK.PlaneKCubicPath
public import SarnakK.PlaneKCubicTest
public import SarnakK.PlaneKCubicRemainder

/-!
# Cubic jet orbits and exact realization on an affine lift
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Cubic
open Malcev PrimeTransfer Heisenberg
open scoped Classical BigOperators

variable {r D : ℕ}

open Derivative.Lattice
open Derivative.Periodic (axis by_axis)

variable (c : ℝ) (L : V r →ₗ[ℝ] ℝ) (B : Form r) (T : Tri r)

def affine (x u : V r) (n : ℤ) := x + (n:ℝ) • u

theorem affine_succ (x u : V r) (n : ℤ) : affine x u (n+1) = affine x u n + u := by
  rw [affine,affine,Int.cast_add,Int.cast_one,add_smul,one_smul,add_assoc]

def orbit (x u : V r) (n : ℤ) := jet c L B T (affine x u n)

def step (g : ℤ → H r) (n : ℤ) := g (n+1)*(g n)⁻¹

theorem second_step (x u : V r) (n : ℤ) :
    step (step (orbit c L B T x u)) n = 1 := by
  have h (m) : step (orbit c L B T x u) m =
      jet c L B T (x+u) * (jet c L B T x)⁻¹ := by
    rw [step,orbit,orbit,affine_succ,jet_step c L B T _ x]
  rw [step,h,h,mul_inv_cancel]

theorem adapted (x u : V r) (h : dim r+2 ≤ D) :
    (table h).Adapted (orbit c L B T x u) := by
  intro k hk i hi n
  have h₀ : 0 < weight i := (wt_bounds (ordered r i)).1
  change weight i < k at hi
  change coord r ((step^[k] (orbit c L B T x u)) n) i = 0
  have hh : ∀ k : ℕ, ∀ n, (step^[k+2] (orbit c L B T x u)) n = 1 := by
    intro j
    induction j with
    | zero => exact second_step c L B T x u
    | succ j ih =>
      intro m
      rw [show j+1+2 = j+2+1 by omega,Function.iterate_succ_apply',step,ih,ih,mul_inv_cancel]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  rw [Nat.add_comm,hh,coord_one]
  rfl

theorem jet_wave {χ : V r → ℂ} (hs : ∀ v, 1/4 < ‖v‖ → χ v = 0)
    (x : V r) (k : Fin r → ℤ) (hk : ‖x+embed k‖ ≤ 1/2) :
    wave (residual T) χ (jet c L B (integralPart T) x) =
      Torus.phase (cubic c L B T (x+embed k)) * χ (x+embed k) := by
  obtain ⟨m,hm⟩ := integral_whole T k
  have he : angle (residual T) (jet c L B (integralPart T) x) k =
      cubic c L B T (x+embed k) + ((-m:ℤ):ℝ) := by
    rw [angle,jet_eval,hm,residual,error,Int.cast_neg]
    simp only [cubic,jet]
    abel
  rw [wave_at _ hs _ (k:=k) hk,patch,he,Torus.phase_periodic,mul_comm]
  rfl

end SarnakK.Hecke.CoordinateInverse.Cubic
