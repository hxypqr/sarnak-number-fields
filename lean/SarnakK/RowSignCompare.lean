module

public import SarnakK.RowSignLevel
public import SarnakK.TwoStepComparison
public import SarnakK.TerminalMatrix

/-!
# Level comparisons for the joint scalar and two-step argument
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

/-- An integral alternating law on real horizontal coordinates. -/
structure SkewLaw (r : ℕ) where
  B : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) →ₗ[ℝ] ℝ
  alt : ∀ x, B x x = 0
  int : ∀ c f : Fin r → ℤ, ∃ n : ℤ, B (column c) (column f) = (n:ℝ)
  scale : ℝ
  pos : 0 ≤ scale
  bound : ∀ x y, |B x y| ≤ scale * ‖x‖ * ‖y‖

def intEval {ι : Type} (P : MvPolynomial ι ℤ) (x : ι → ℝ) : ℝ :=
  eval₂Hom (Int.castRingHom ℝ) x P

/-- The right polynomial has bounded degree and belongs to the
pullback lattice even if the horizontal shifts are very large. -/
structure Compare (e : Coordinates K) (L : SkewLaw r) (d : ℕ) (M : 𝓞 K)
    (g h : PathV) (a b : 𝓞 K) (E : PathV) (c : Zr) (D : Poly) : Prop where
  level : PolyLevel e d M D
  eqn : Compares L.B (g ∘ timeMul e a) (h ∘ timeMul e b) E (right (column c) (intEval D))

variable {e : Coordinates K} {L : SkewLaw r} {M a b c : 𝓞 K}
    {g h k E F : (Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ}
    {u v : Fin r → ℤ} {D P : MvPolynomial (Fin (Module.finrank ℚ K)) ℤ}

theorem Compare.refl (e : Coordinates K) (L : SkewLaw r) (d : ℕ) (M : 𝓞 K)
    (g : PathV) (a : 𝓞 K) : Compare e L d M g g a a 0 0 0 := by
  refine ⟨PolyLevel.zero,?_⟩
  intro t
  have h₀ : column (0 : Zr) = 0 := by ext; simp [column]
  simp [h₀,right,TwoStep.mul,intEval]

theorem Compare.reverse (H : Compare e L d M g h a b E u D) :
    Compare e L d M h g b a (fun t => inverse (E t)) (-u) (-D) := by
  refine ⟨H.level.neg,?_⟩
  have hh : (fun t => inverse (right (column u) (intEval D) t)) =
      right (column (-u)) (intEval (-D)) := by
    ext <;> simp [inverse,right,column,intEval]
  rw [← hh]
  exact TwoStep.reverse L.alt H.eqn

theorem Compare.substitute (H : Compare e L d M g h a b E u D) (p : 𝓞 K) :
    Compare e L d M g h (a*p) (b*p) (E ∘ timeMul e p) u (Horizontal.pull e p D) := by
  refine ⟨H.level.substitute p,?_⟩
  intro t
  simp only [Function.comp_apply,timeMul_mul,right,intEval,Horizontal.pull_eval]
  exact H.eqn (timeMul e p t)

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 900000 in
theorem Compare.compose (H : Compare e L d M g h a b E u D)
    (H' : Compare e L d M h k b c F v P) :
    ∃ n : ℤ, Compare e L d M g k a c (fun t => TwoStep.mul L.B (E t) (F t))
      (v+u) (P+D+C n) := by
  obtain ⟨n,hn⟩ := L.int v u
  refine ⟨n,(H'.level.add H.level).add (PolyLevel.constant n),?_⟩
  have hh : (fun t => TwoStep.mul L.B (right (column v) (intEval P) t)
      (right (column u) (intEval D) t)) = right (column (v+u)) (intEval (P+D+C n)) := by
    funext t
    refine Prod.ext ?_ ?_
    · ext; simp [TwoStep.mul,right,column]
    simp only [TwoStep.mul,right,intEval,map_add,eval₂Hom_C,hn]
    rfl
  rw [← hh]
  exact TwoStep.compose H.eqn H'.eqn

theorem Compare.descend (H : Compare e L d M g h (a*c) (b*c) E u (Horizontal.pull e c P))
    (hc : c ≠ 0) (hp : PolyLevel e d M P) :
    Compare e L d M g h a b (E ∘ (timeMulEquiv e hc).symm) u P := by
  refine ⟨hp,?_⟩
  intro t
  have he := H.eqn ((timeMulEquiv e hc).symm t)
  have ht : timeMul e c ((timeMulEquiv e hc).symm t) = t := (timeMulEquiv e hc).apply_symm_apply t
  simp only [Function.comp_apply,timeMul_mul,right,intEval,Horizontal.pull_eval,ht] at he ⊢
  exact he

end SarnakK.SimLift
