module

public import SarnakK.RealizeKQuasiCyclic

/-!
# Explicit bracket quadratic words at logarithmic rank

Both horizontal components are affine in the integer input. The
vertical component is quadratic. Only the bounded matrix in the
integer lift and the fixed radius-one-quarter cutoff enter the
Lipschitz constant of the observable.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Quasi
open Heisenberg
open scoped Classical BigOperators ComplexConjugate

variable {r D N : ℕ} {f : ℤ → ℝ} {w : ℤ → ℂ}

def QuadraticWord (r : ℕ) (w : ℤ → ℂ) : Prop :=
  (∀ n, ‖w n‖ ≤ 1) ∧
  ∃ (x L : ℤ → Fin r → ℝ) (P : ℤ → ℝ) (Q : Fin r → Fin r → ℝ),
    AffineSteps x ∧ AffineSteps L ∧ QuadSteps P ∧
    (∀ i j, |Q i j| ≤ 1) ∧ w = liftedQuadratic x L P Q (tent (1/4))

theorem QuadraticWord.filtered (h : QuadraticWord r w)
    (hd : 4+100*(r+1)^2 ≤ D) :
    ∃ T : Table (r+r+1) 2 D, ∃ F : T.G → ℂ, T.BoundedTest F ∧
      ∃ g : ℤ → T.G, T.Adapted g ∧ ∀ n, F (g n) = w n := by
  obtain ⟨_,x,L,P,Q,hx,hL,hP,hQ,rfl⟩ := h
  exact heisenberg_test x L P Q _ ((1/4:ℝ)⁻¹) hx hL hP hQ (by positivity)
    (tent_norm (by norm_num)) (fun v hv => tent_support (by norm_num) v hv.le)
    (tent_lip (by norm_num)) (by norm_num; exact_mod_cast hd)

variable [NeZero N]
local notation "G" => ZMod (2*N)

theorem word_of_chart {S : Finset (AddChar G ℂ)} (C : Lattice.Chart S r)
    (Q : Lattice.Form r) (y : G) (χ : AddChar G ℂ) {δ : ℝ}
    (hc : δ ≤ ‖coefficient (fun t => cyclic N f (y+t) *
      Torus.phase (Q (C.log t) (C.log t)) * tent (1/4) (C.log t)) χ‖) :
    ∃ w : ℤ → ℂ, QuadraticWord r w ∧ δ ≤ ‖𝔼 n ∈ positiveInterval N, (f n:ℂ)*w n‖ := by
  obtain ⟨u,hu⟩ := Torus.cyclic_phase χ
  let α := C.log 1
  let t := C.log (-y)
  let v (n : ℤ) := C.log (modMap N n-y)
  let w (n : ℤ) := tent (1/4) (v n) * Torus.phase (Q (v n) (v n) + (n:ℝ)*u 0)
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · intro n
    rw [show w n = _ * Torus.phase _ from rfl,norm_mul,Torus.phase_norm,mul_one]
    exact tent_norm (by norm_num) _
  · obtain ⟨R,hR,he⟩ := reduce_quadratic (entries Q)
    refine ⟨_,_,_,R,affine_linear α t,
      affine_linear (grad (entries Q) α) (grad (entries Q) t),
      quadratic_polynomial (Q t t) (Q α t+Q t α+u 0) (Q α α),hR,?_⟩
    funext n
    obtain ⟨k,hk⟩ := translate_lift y C.log C.carry n
    have hh : ‖(n:ℝ) • α+t+embed k‖ ≤ 1/2 := by
      rw [show (n:ℝ) • α+t+embed k = v n from hk.symm]
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i =>
        (Real.norm_eq_abs _).le.trans (C.half _ i)
    rw [← he]
    unfold w v
    rw [hk]
    exact (lifted_at (by norm_num : (0:ℝ) < 1/4) le_rfl α t Q (u 0) n k hh).symm
  let W (a : G) := Torus.phase (Q (C.log a) (C.log a)) * tent (1/4) (C.log a) * χ a
  have he (n : ℤ) : W (modMap N n-y) = w n * χ (-y) := by
    have hχ : χ (modMap N n-y) = Torus.phase ((n:ℝ)*u 0) * χ (-y) := by
      rw [sub_eq_add_neg,χ.map_add_eq_mul]
      exact congrArg (fun z => z*χ (-y)) (hu n).symm
    unfold W w v
    rw [hχ,Torus.phase_add]
    ring
  have hh : coefficient (fun t => cyclic N f (y+t) *
      Torus.phase (Q (C.log t) (C.log t)) * tent (1/4) (C.log t)) χ =
      ((𝔼 n ∈ positiveInterval N, (f n:ℂ) * w n) * χ (-y))/2 := by
    calc
      _ = 𝔼 a, cyclic N f (y+a) * W a := by
        refine Finset.expect_congr rfl fun a _ => ?_
        unfold W
        ring
      _ = _ := by
        rw [shifted_weight y W f,Finset.expect_mul]
        congr 1
        exact Finset.expect_congr rfl fun n _ => by rw [he,← mul_assoc]
  rw [hh,norm_div,norm_mul,χ.norm_apply,mul_one,Complex.norm_ofNat] at hc
  exact hc.trans (div_le_self (norm_nonneg _) (by norm_num))

end SarnakK.Hecke.CoordinateInverse.Derivative.Quasi
