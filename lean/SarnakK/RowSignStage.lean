module

public import SarnakK.RowSignControl
public import SarnakK.RowSignGrid

/-!
# Stages with a common right level and controlled comparisons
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

structure Stage (e : Coordinates K) (r : ℕ) where
  law : SkewLaw r
  h : ℝ
  pos : 0 < h
  d : ℕ
  M : 𝓞 K
  nonzero : M ≠ 0
  g : 𝓞 K → ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

def Stage.weight (A : Stage e r) (x a : 𝓞 K) (t : V) : ℝ :=
  1 + ‖timeMul e a t - rawTime e x‖ / A.h

theorem Stage.weight_one (A : Stage e r) (x a : 𝓞 K) (t : V) : 1 ≤ A.weight x a t :=
  le_add_of_nonneg_right (div_nonneg (norm_nonneg _) A.pos.le)

theorem Stage.weight_mul (A : Stage e r) (x a b : 𝓞 K) :
    A.weight x (a*b) = A.weight x a ∘ timeMul e b := by
  ext t
  simp only [weight,timeMul_mul,Function.comp_apply]

structure Link (A : Stage e r) (x a y b : 𝓞 K) (E : PathV) (u : Zr) (D : Poly)
    (T : ℝ) (k : ℕ) : Prop where
  compare : Compare e A.law A.d A.M (A.g x) (A.g y) a b E u D
  control : Control (A.weight x a) (A.weight y b) E T k

def Related (A : Stage e r) (x p y q : 𝓞 K) (T : ℝ) (k : ℕ) : Prop :=
  ∃ E u D, Link A x q y p E u D T k

variable {A : Stage e r} {x y z a b c p q : 𝓞 K} {T : ℝ} {k : ℕ}
    {E F : (Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ}
    {u v : Fin r → ℤ} {D P : MvPolynomial (Fin (Module.finrank ℚ K)) ℤ}

theorem Link.reverse (H : Link A x a y b E u D T k) :
    Link A y b x a (fun t => inverse (E t)) (-u) (-D) T k :=
  ⟨H.compare.reverse,H.control.reverse⟩

theorem Link.substitute (H : Link A x a y b E u D T k) (p : 𝓞 K) :
    Link A x (a*p) y (b*p) (E ∘ timeMul e p) u (Horizontal.pull e p D) T k := by
  refine ⟨H.compare.substitute p,?_⟩
  rw [A.weight_mul,A.weight_mul]
  exact H.control.substitute _

theorem Link.mono (H : Link A x a y b E u D T k) {T' : ℝ} {k' : ℕ}
    (ht : T ≤ T') (hk : k ≤ k') : Link A x a y b E u D T' k' :=
  ⟨H.compare,H.control.mono ht hk⟩

theorem Link.compose (H : Link A x a y b E u D T k) (H' : Link A y b z c F v P T k) :
    ∃ n : ℤ, Link A x a z c (fun t => TwoStep.mul A.law.B (E t) (F t)) (v+u)
      (P+D+C n) (mergePrice A.law.scale T k) (k+k) := by
  obtain ⟨n,hn⟩ := H.compare.compose H'.compare
  exact ⟨n,hn,Control.compose A.law H.control H'.control⟩

theorem Link.descend (H : Link A x (a*c) y (b*c) E u (Horizontal.pull e c P) T k)
    (hc : c ≠ 0) (hp : PolyLevel e A.d A.M P) :
    Link A x a y b (E ∘ (timeMulEquiv e hc).symm) u P T k := by
  refine ⟨H.compare.descend hc hp,?_⟩
  have h := H.control.substitute (timeMulEquiv e hc).symm
  have he (x a : 𝓞 K) : A.weight x (a*c) ∘ (timeMulEquiv e hc).symm = A.weight x a := by
    funext t
    rw [A.weight_mul,Function.comp_apply,Function.comp_apply,
      show timeMul e c ((timeMulEquiv e hc).symm t) = t from
        (timeMulEquiv e hc).apply_symm_apply t]
  rwa [he,he] at h

theorem Related.refl (A : Stage e r) (x p : 𝓞 K) (hT : 1 ≤ T) (k : ℕ) :
    Related A x p x p T k := by
  have h₁ (t : V) := zero_le_one.trans (A.weight_one x p t)
  have h₂ (t : V) := le_mul_of_one_le_left (h₁ t) hT
  refine ⟨0,0,0,Compare.refl _ _ _ _ _ _,hT,A.weight_one _ _,A.weight_one _ _,h₂,h₂,?_,?_⟩
  all_goals
    intro t
    rw [Pi.zero_apply,norm_zero]
    exact mul_nonneg (zero_le_one.trans hT) (pow_nonneg (h₁ t) _)

theorem Related.symm (H : Related A x p y q T k) : Related A y q x p T k := by
  obtain ⟨E,u,D,h⟩ := H
  exact ⟨_,_,_,h.reverse⟩

theorem Related.mono (H : Related A x p y q T k) {T' : ℝ} {k' : ℕ}
    (ht : T ≤ T') (hk : k ≤ k') : Related A x p y q T' k' := by
  obtain ⟨E,u,D,h⟩ := H
  exact ⟨E,u,D,h.mono ht hk⟩

end SarnakK.SimLift
