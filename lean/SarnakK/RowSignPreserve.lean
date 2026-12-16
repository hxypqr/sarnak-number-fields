module

public import SarnakK.RowSignClean
public import SarnakK.RowSignExpansion

/-!
# Removing the nonconstant right centre and preserving the initial edge errors
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Overlap
open ColourMatrix (column applyReal IntegralOver)
variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {e : Coordinates K} {d r n : ℕ}

variable {A : Stage e r} {W : EdgeBook e r I P}
    {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    {T E : ℝ} {k : ℕ}

open Filter Hecke TwoStep

def Stage.reduce (A : Stage e r) (R : 𝓞 K → PolyR) : Stage e r :=
  {A with g := fun x t => ((A.g x t).1,(A.g x t).2 - eval t (R x))}

variable {R : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1100000 in
theorem Link.reduce {x y p q : 𝓞 K} {F : V → (Fin r → ℝ) × ℝ} {u : Fin r → ℤ} {Z : Poly}
    (h : Link A x q y p F u Z T k)
    (hr : realPull e q (R x) - realPull e p (R y) = realPoly Z - C (Z.coeff 0:ℝ)) :
    Link (A.reduce R) x q y p F u (C (Z.coeff 0)) T k := by
  refine ⟨⟨PolyLevel.constant _,?_⟩,h.control⟩
  intro t
  have hx := congrArg Prod.fst (h.compare.eqn t)
  have hz := congrArg Prod.snd (h.compare.eqn t)
  have he := congrArg (eval t) hr
  rw [map_sub,map_sub,realPull_eval,realPull_eval,realPoly_eval,eval_C] at he
  refine Prod.ext hx ?_
  simp only [Function.comp_apply,Stage.reduce,TwoStep.mul,right,intEval,eval₂Hom_C] at hz ⊢
  rw [hz]
  linear_combination -he

theorem Clean.preserve {m : ℕ} {L : ℝ} (h : Clean W G S z d m L R)
    (h₀ : W.Valid A (inside G S) T k) :
    ∀ a ∈ inside G S, Link (A.reduce R) a.1.1.val a.1.2.val a.2.1.val a.2.2.val
      (W.E a) (W.u a) (C ((W.D a).coeff 0)) T k :=
  fun a ha => (h₀ a ha).reduce (h.edge a ha)

theorem all_growth (e : Coordinates K) (d : ℕ) :
    ∀ᶠ Q : ℕ in atTop, ∀ (B : BallSupply K) (P : Finset (𝓞 K)), P ⊆ B.T Q →
      ∀ j : Fin d, Growth (allPull e d j) P (j.val+1) ((Q:ℝ)^(d+1)) := by
  have h : ∀ᶠ Q : ℕ in atTop, ∀ j : Fin d, ∀ B : BallSupply K, ∀ p ∈ B.T Q,
      ∀ v : Powers J (j.val+1) → ℝ,
      ‖applyReal (pullMatrix e (j.val+1) p) v‖ ≤ (Q:ℝ)^(j.val+1+1) * ‖v‖ ∧
      ‖v‖ ≤ 2⁻¹ * ‖applyReal (pullMatrix e (j.val+1) p) v‖ :=
    eventually_all.mpr fun j => prime_expansion e (Nat.succ_pos j.val)
  filter_upwards [h,eventually_ge_atTop 1] with Q hQ h₁ B P hp j
  have hq : 1 ≤ (Q:ℝ) := by exact_mod_cast h₁
  refine ⟨allPull_colour e d j,one_le_pow₀ hq,?_,fun p h v => (hQ j B p (hp h) v).2⟩
  intro p h v
  exact (hQ j B p (hp h) v).1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hq (Nat.succ_le_succ j.isLt)) (norm_nonneg _))

end SarnakK.SimLift
