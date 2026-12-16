module

public import SarnakK.RealizeKDerivativeHeavy

/-!
# Iterated derivatives and their coordinate slices

Insertion of a step at any position gives a single derivative of the
lower-order tuple. The average of the resulting order-two powers is
the original higher Gowers power.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {d : ℕ}

def iter : (d : ℕ) → (G → ℂ) → (Fin d → G) → G → ℂ
  | 0, f, _ => f
  | d+1, f, h => iter d (multiplicativeDiff f (h 0)) (Fin.tail h)

theorem iter_cons (f : G → ℂ) (t : G) (h : Fin d → G) :
    iter (d+1) f (Fin.cons t h) = iter d (multiplicativeDiff f t) h := by
  rw [iter,Fin.cons_zero,Fin.tail_cons]

theorem iter_bound {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (h : Fin d → G) (x : G) :
    ‖iter d f h x‖ ≤ 1 := by
  induction d generalizing f with
  | zero => exact hf _
  | succ d ih =>
    rw [iter]
    exact ih (diff_bound hf _) _

theorem commute (f : G → ℂ) (t s : G) :
    multiplicativeDiff (multiplicativeDiff f t) s =
      multiplicativeDiff (multiplicativeDiff f s) t := by
  funext x
  simp only [multiplicativeDiff,map_mul,add_right_comm x s t]
  ring

theorem iter_comm (f : G → ℂ) (t : G) (h : Fin d → G) :
    iter d (multiplicativeDiff f t) h = multiplicativeDiff (iter d f h) t := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [iter,iter,commute f t,ih]

def insert (j : Fin (d+1)) (h : Fin d → G) (t : G) : Fin (d+1) → G :=
  Fin.insertNth j t h

theorem iter_insert (j : Fin (d+1)) (f : G → ℂ) (h : Fin d → G) (t : G) :
    iter (d+1) f (insert j h t) = multiplicativeDiff (iter d f h) t := by
  unfold insert
  induction d generalizing f with
  | zero =>
    have hj : j = 0 := by omega
    rw [hj,Fin.insertNth_zero',iter_cons,iter_comm]
  | succ d ih =>
    cases j using Fin.cases with
    | zero => rw [Fin.insertNth_zero',iter_cons,iter_comm]
    | succ i =>
      have hh : (Fin.cons (h 0) (Fin.tail h) : Fin (d+1) → G) = h := Fin.cons_self_tail h
      rw [← hh,Fin.insertNth_succ_cons,iter_cons,ih,iter_cons]

variable [Fintype G]

omit [AddCommGroup G] in
theorem slice_average (j : Fin (d+1)) (F : (Fin (d+1) → G) → ℝ) :
    (𝔼 h, F h) = 𝔼 h : Fin d → G, 𝔼 t : G, F (insert j h t) := by
  rw [Finset.expect_comm Finset.univ Finset.univ (fun h t => F (insert j h t))]
  symm
  let e := Fin.insertNthEquiv (fun _ : Fin (d+1) => G) j
  calc
    _ = 𝔼 p : G × (Fin d → G), F (e p) := by
      rw [← Finset.univ_product_univ,Finset.expect_product]
      rfl
    _ = _ := Fintype.expect_equiv e _ _ fun _ => rfl

theorem iter_average (d : ℕ) (f : G → ℂ) :
    gowersPower (d+1) f = 𝔼 h : Fin d → G, gowersPower 1 (iter d f h) := by
  induction d generalizing f with
  | zero => simp only [iter,Fintype.expect_const]
  | succ d ih =>
    rw [gowersPower,slice_average 0,Finset.expect_comm Finset.univ Finset.univ
      (fun h t => gowersPower 1 (iter (d+1) f (insert 0 h t)))]
    refine Finset.expect_congr rfl fun t _ => ?_
    rw [ih]
    simp only [insert,Fin.insertNth_zero',iter_cons]

end SarnakK.Hecke.CoordinateInverse.Derivative
