module

public import SarnakK.RowSignSup

/-!
# Numerical terminal error bound from the local geometric data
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

def errorCost (σ : Type) [Fintype σ] (d k : ℕ) (B C Q T X H F : ℝ) : ℝ :=
  F * centralCost B (T*(1+C+X)^k) (termCount σ d * H * (C*Q)^d)

theorem Stage.weight_bound {Q C X : ℝ} (b : Band e P Q C)
    (hq : Q ≤ A.h) {x a : 𝓞 K} (hx : ‖rawTime e x‖ ≤ X*A.h) (ha : a ∈ P)
    {t : V} (ht : ‖t‖ ≤ 1) :
    A.weight x a t ≤ 1+C+X := by
  have he : ‖timeMul e a t‖ ≤ C*A.h := ((timeMul e a).le_opNorm t).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ht).trans
      ((b.expand _ ha).trans (mul_le_mul_of_nonneg_left hq (zero_le_one.trans b.one))))
  rw [Stage.weight,add_assoc]
  apply add_le_add_right
  rw [div_le_iff₀ A.pos,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add he hx)

theorem PolyLevel.defect_degree {p q : 𝓞 K} {X Y : PolyR} {Z : Poly}
    (h : PolyLevel e A.d A.M Z) (hx : X.totalDegree ≤ A.d) (hy : Y.totalDegree ≤ A.d) :
    (defect e p q X Y Z).totalDegree ≤ A.d :=
  (totalDegree_sub _ _).trans
    (max_le ((totalDegree_sub _ _).trans (max_le ((realPull_degree _ _ _).trans hx)
      ((realPull_degree _ _ _).trans hy))) ((realPoly_degree _).trans h.degree))

set_option maxHeartbeats 1500000 in
theorem model_error (e : Coordinates K) (d : ℕ) :
    ∃ F : ℝ, 0 < F ∧ ∀ {r : ℕ} {A : Stage e r}, A.d = d →
      ∀ {I P : Finset (𝓞 K)} {G : Arcs I P} {W : EdgeBook e r I P}
        {T H Q C X : ℝ} {k : ℕ} {z : 𝓞 K → PolyR}, Band e P Q C →
      1 ≤ Q → Q ≤ A.h → (∀ x ∈ I, ‖rawTime e x‖ ≤ X*A.h) →
      Model A I z H → W.Valid A G T k →
      W.ErrorBound G z A.d (errorCost J A.d k A.law.scale C Q T X H F) := by
  obtain ⟨F,hF,h⟩ := unit_bound J d
  refine ⟨F,hF,?_⟩
  intro r A hA I P G W T H Q C X k z b h₁ hq hX hm hw
  subst d
  have hc := b.one
  have hn := hm.nonneg
  have hC : 1 ≤ C*Q := one_le_mul_of_one_le_of_one_le hc h₁
  have ht := termCount_pos J A.d
  rintro ⟨⟨x,q⟩,⟨y,p⟩⟩ ha j
  let a := ((x,q),(y,p))
  have hl : Link A x.val q.val y.val p.val (W.E a) (W.u a) (W.D a) T k := hw a ha
  have ht' := hl.control.one
  have hx : 0 ≤ X := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hX _ x.property)) A.pos
  have hd := PolyLevel.defect_degree (A := A) (p := p.val) (q := q.val) hl.compare.level
    (hm.central _ x.property).1 (hm.central _ y.property).1
  change ‖blocks A.d (W.residual z x.val q.val y.val p.val) j‖ ≤ _
  rw [EdgeBook.residual,W.at_arc]
  apply h _ hd _
    (centralCost_nonneg A.law.pos (by positivity : 0 ≤ T*(1+C+X)^k)
      (by positivity : 0 ≤ termCount J A.d * H * (C*Q)^A.d)) _ j
  intro t ht
  have hb (p : ↥P) : ‖timeMul e p.val t‖ ≤ C*Q :=
    ((timeMul e p.val).le_opNorm t).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ht).trans (b.expand _ p.property))
  exact hl.defect_value hm x.property y.property t
    ((hl.control.left _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (A.weight_one _ _ _))
        (Stage.weight_bound (A := A) b hq (hX _ x.property) q.property ht) _) (zero_le_one.trans ht')))
    (hm.value hC x.property (hb q)) (hm.value hC y.property (hb p))

end SarnakK.SimLift
