module

public import SarnakK.TwistComparison
public import SarnakK.EdgeParseval

/-!
# A positive sum of differences of phases at labelled endpoints
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Frequency
open MeasureTheory CompactFourier
open scoped Classical BigOperators ComplexConjugate

variable {Ω I J V B : Type} [MeasurableSpace Ω] [Fintype I] [Fintype B]
    {μ : Measure Ω} {A : Finset V} {E : Finset ((↥A × J) × (↥A × J))}
    {Y N C W e : ℝ}


def modulated {T : Type} (z : Ω → T → ℂ) (a : B → T → ℂ) (k : B × B)
    (ξ : Ω) (x : T) := z ξ x * (a k.1 x * conj (a k.2 x))

def resonance (a : B → ↥A → ℂ) (g : B → I → ℂ) (x y : ↥A) (p q : I) (i : B) :=
  a i x * g i p * conj (a i y * g i q)

omit [Fintype I] [MeasurableSpace Ω] in
theorem packet_sum (v : B → ℂ) (z : ℂ) :
    (∑ k : B × B, (z * (v k.1 * conj (v k.2))).re) = ‖∑ i, v i‖^2 * z.re := by
  rw [← Complex.re_sum,Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,← map_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    mul_comm,Complex.re_ofReal_mul]

omit [Fintype I] [MeasurableSpace Ω] in
theorem packet_identity (z : Ω → ↥A → ℂ) (χ : Ω → I → ℂ)
    (a : B → ↥A → ℂ) (g : B → I → ℂ) (x y : ↥A) (p q : I) (ξ : Ω) :
    (∑ k, pairPhase (modulated z a k) (modulated χ g k) x y p q ξ) =
      ‖∑ i, resonance a g x y p q i‖^2 * pairPhase z χ x y p q ξ := by
  unfold pairPhase
  rw [← packet_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold modulated resonance
  simp only [map_mul,starRingEnd_apply,star_star]
  congr 1
  ring

omit [Fintype I] in
theorem packet_weight (z : Ω → ↥A → ℂ) (χ : Ω → I → ℂ) (w : Ω → ℝ)
    (a : B → ↥A → ℂ) (g : B → I → ℂ) (x y : ↥A) (p q : I)
    (h : ∀ k, Integrable (fun ξ => w ξ *
      pairPhase (modulated z a k) (modulated χ g k) x y p q ξ) μ) :
    (∑ k, pairWeight μ (modulated z a k) (modulated χ g k) w x y p q) =
      ‖∑ i, resonance a g x y p q i‖^2 * pairWeight μ z χ w x y p q := by
  unfold pairWeight
  rw [← integral_finsetSum _ (fun k _ => h k),← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [← Finset.mul_sum,packet_identity,mul_left_comm]

omit [MeasurableSpace Ω] in
theorem packet_lower (v : B → ℂ) (h : ∀ i, ‖v i - 1‖ ≤ 1/2) :
    ((Fintype.card B:ℝ)/2)^2 ≤ ‖∑ i, v i‖^2 := by
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  calc
    _ = ∑ _ : B, (1:ℝ)/2 := by simp [div_eq_mul_inv]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      have he := (Complex.abs_re_le_norm _).trans (h i)
      rw [Complex.sub_re,Complex.one_re] at he
      linarith only [(abs_le.mp he).1]

end SarnakK.Frequency
