module

public import SarnakK.PlaneKHeisTest

/-!
# Polynomial trajectories with affine horizontal blocks
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Heisenberg
open Malcev PrimeTransfer MvPolynomial
open scoped Classical BigOperators

variable {r D : ℕ}

def AffineSteps (x : ℤ → Space r) : Prop :=
  ∀ n, x (n+2)-x (n+1) = x (n+1)-x n

def QuadSteps (P : ℤ → ℝ) : Prop :=
  ∀ n, P (n+3)-3*P (n+2)+3*P (n+1)-P n = 0

def path (x y : ℤ → Space r) (P : ℤ → ℝ) (n : ℤ) : H r := ⟨x n,y n,P n⟩

variable {x y : ℤ → Space r} {P : ℤ → ℝ}

def step (g : ℤ → H r) (n : ℤ) := g (n+1) * (g n)⁻¹

def curvature (x y : ℤ → Space r) (P : ℤ → ℝ) (n : ℤ) :=
  P (n+2)-2*P (n+1)+P n - pair (y (n+1)-y n) (x (n+1)-x n)

theorem second_step (hx : AffineSteps x) (hy : AffineSteps y) (P : ℤ → ℝ) (n : ℤ) :
    step (step (path x y P)) n = ⟨0,0,curvature x y P n⟩ := by
  simp only [step,path,mul_inv,show n+1+1=n+2 by omega,hx n,hy n,sub_self,pair_zero_left,sub_zero]
  unfold curvature
  rw [pair_sub_right]
  ring_nf

theorem third_step (hx : AffineSteps x) (hy : AffineSteps y) (hp : QuadSteps P) (n : ℤ) :
    step (step (step (path x y P))) n = 1 := by
  have h : curvature x y P (n+1) = curvature x y P n := by
    simp only [curvature,show n+1+2=n+3 by omega,show n+1+1=n+2 by omega,hx n,hy n]
    linarith [hp n]
  rw [step,second_step hx hy,second_step hx hy,h,mul_inv_cancel]

theorem adapted (h : r+2 ≤ D) (hx : AffineSteps x) (hy : AffineSteps y) (hp : QuadSteps P) :
    (table h).Adapted (path x y P) := by
  intro k hk i hi n
  change weight i < k at hi
  change atIndex ((step^[k] (path x y P)) n) i = 0
  interval_cases k
  · omega
  · unfold weight at hi
    split at hi <;> omega
  · change atIndex (step (step (path x y P)) n) i = 0
    rw [second_step hx hy]
    rcases index_cases i with ⟨j,rfl⟩|⟨j,rfl⟩|rfl
    · exact at_left _ _
    · exact at_right _ _
    simp [weight] at hi
  change atIndex (step (step (step (path x y P))) n) i = 0
  rw [third_step hx hy hp]
  exact congrFun (coord_one r) i

theorem AffineSteps.adjust {L : ℤ → Space r} (hx : AffineSteps x)
    (hl : AffineSteps L) (Q : Fin r → Fin r → ℝ) :
    AffineSteps (fun n => L n - grad Q (x n)) := by
  intro n
  dsimp only
  rw [sub_sub_sub_comm,← grad_sub,hl n,hx n,grad_sub,sub_sub_sub_comm (L (n+1))]

theorem quad_increment (Q : Fin r → Fin r → ℝ) (u v : Space r) :
    quad Q (u+v+v) - 2*quad Q (u+v) + quad Q u = 2*quad Q v := by
  rw [quad_add,quad_add,grad_add,pair_add_left,grad_pair Q v]
  simp only [quad]
  ring

theorem second_quad (hx : AffineSteps x) (Q : Fin r → Fin r → ℝ) (n : ℤ) :
    quad Q (x (n+2)) - 2*quad Q (x (n+1)) + quad Q (x n) = 2*quad Q (x (n+1)-x n) := by
  have he : x n + (x (n+1)-x n) + (x (n+1)-x n) = x (n+2) := by
    rw [add_sub_cancel,← hx n,add_sub_cancel]
  have hh := quad_increment Q (x n) (x (n+1)-x n)
  rw [he,add_sub_cancel] at hh
  exact hh

theorem QuadSteps.adjust (hp : QuadSteps P) (hx : AffineSteps x)
    (Q : Fin r → Fin r → ℝ) : QuadSteps (fun n => P n - quad Q (x n)) := by
  intro n
  have h₁ := second_quad hx Q (n+1)
  rw [show n+1+2=n+3 by omega,show n+1+1=n+2 by omega,hx n] at h₁
  dsimp only
  linarith [hp n,second_quad hx Q n]

end SarnakK.Hecke.CoordinateInverse.Heisenberg
