module

public import SarnakK.RealizeKPairProjection
public import SarnakK.RealizeKPairWalk
public import SarnakK.RaisingBridgeInterpolation

/-!
# Scalar smoothness after applying a horizontal form
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev Lifting OrdinaryLaw Lifting.Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D a b L : ℕ}

def unitFactor (r s : ℕ) := (Horizontal.unit_polynomial_lip (Fin r) s).choose

theorem value_small (h : NilSize M s D) (w : HorizontalForm M s (D^a))
    (hu : unitFactor p.dim s ≤ D) (hd : (s+1)^p.dim ≤ D)
    {x : M.G} (hx : ‖M.law.coord x‖ ≤ 1) :
    |w.value x| ≤ (D:ℝ)^(a+2) * ‖M.law.coord x‖ := by
  have he : ∀ v : Space p.dim, ‖v‖ ≤ 1 → |MvPolynomial.eval v w.realPoly| ≤ (D:ℝ)^(a+1) := by
    intro v hv
    refine (w.eval_bound le_rfl (fun i => by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ _).trans hv)).trans ?_
    rw [one_pow,mul_one,Nat.cast_pow,pow_succ']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
  have h₁ : ‖M.law.coord 1‖ ≤ 1 := by rw [h.identity,norm_zero]; exact zero_le_one
  have hl := (Horizontal.unit_polynomial_lip (Fin p.dim) s).choose_spec.2
    w.realPoly w.degree_real _ (by positivity) he _ _ hx h₁
  change |w.value x - w.value 1| ≤ unitFactor p.dim s * (D:ℝ)^(a+1) *
    ‖M.law.coord x - M.law.coord 1‖ at hl
  rw [w.value_one,h.identity,sub_zero,sub_zero] at hl
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [pow_succ' (D:ℝ) (a+1)]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

def CharSteps (e : Coordinates K) (M : Realization p) (L B : ℕ) (ε : 𝓞 K → M.G) :=
  ∀ t, PositiveBox e L t → ∀ j, PositiveBox e L (t+timeBasis e j) →
    ‖M.law.coord (ε (t+timeBasis e j)*(ε t)⁻¹)‖ ≤ (B:ℝ)/L

theorem CharSteps.increments (h : NilSize M s D) (w : HorizontalForm M s (D^a))
    (hu : unitFactor p.dim s ≤ D) (hd : (s+1)^p.dim ≤ D)
    (hD : 0 < D) (hL : D^b ≤ L) {ε : 𝓞 K → M.G}
    (hε : CharSteps e M L (D^b) ε) : Increments e L ((D:ℝ)^(a+2+b)) (fun t => w.value (ε t)) := by
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr ((pow_pos hD b).trans_le hL)
  intro t ht i hi
  have hstep := hε t ht i hi
  have hx := hstep.trans ((div_le_one hL').mpr (Nat.cast_le.mpr hL))
  have h₀ := value_small h w hu hd hx
  rw [w.value_add,w.value_inv,← sub_eq_add_neg] at h₀
  refine h₀.trans ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq ?_)
  rw [← mul_div_assoc,Nat.cast_pow,pow_add (D:ℝ) _ b]

end SarnakK.PrimeTransfer.MarkWave.NilPair
