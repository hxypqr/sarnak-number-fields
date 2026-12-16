module

public import SarnakK.RowSignMarks

/-!
# Uniqueness of the positive central coefficients on unmarked products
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

open TwoStep
open ColourMatrix (column)
variable {r d : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "Zr" => (Fin r → ℤ)
local notation "PathV" => ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

variable {e : Coordinates K}

variable {A : Stage e r} {x y z a b c p q : 𝓞 K} {T : ℝ} {k : ℕ}
    {E F : (Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ}
    {u v : Fin r → ℤ} {D P : MvPolynomial (Fin (Module.finrank ℚ K)) ℤ}

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
theorem Link.clear_form (H : Link A x a y b E u D T k) (H' : Link A x a y b F v P T k)
    (ha : a ≠ 0) (hc : A.Clear x a T k) :
    form A.law.B (column u - column v) = 0 := by
  by_contra hne
  have hcol : column (u-v) = column u - column v := by
    ext
    simp [column]
  rw [← hcol] at hne
  have hs := A.law.mem_forms (u := u-v) (by rw [hcol]; exact H.delta H' ha) hne
  apply hc _ hs
  obtain ⟨n,hn⟩ := A.law.int v u
  have hd := (PolyLevel.constant (e := e) (d := A.d) (M := A.M) n).sub
    (H.compare.level.sub H'.compare.level)
  refine ⟨_,hd.degree,?_⟩
  intro t ht
  have hm : t ∈ A.window x a := by
    rw [Set.mem_preimage,Metric.mem_closedBall,dist_eq_norm] at ht
    exact ht
  have ht₀ := H.control.one
  have h := (small_product (by positivity) A.law.pos A.law.bound
    H'.small (small_inverse H.small) t hm).2
  dsimp only at h
  rw [comparison_difference A.law.alt H.compare.eqn H'.compare.eqn t,hn] at h
  simp only [Function.comp_apply,Stage.test,hcol,Nat.cast_one,one_mul,map_sub,eval₂Hom_C,
    Int.coe_castRingHom]
  change |form A.law.B (column u - column v) (A.g x (timeMul e a t)).1 -
    ((n:ℝ) - (intEval D t - intEval P t))| ≤ A.price T k
  rw [show ∀ f i j n : ℝ, f - (n - (i-j)) = f+i-j-n by intros; ring]
  exact h

theorem Link.unique (H : Link A x a y b E u D T k) (H' : Link A x a y b F v P T k)
    (ha : a ≠ 0) (hc : A.Clear x a T k) (hR : A.Room a T k) :
    ∃ n : ℤ, D - P = C n :=
  H.rigid H' ha hR (H.clear_form H' ha hc)

end SarnakK.SimLift
