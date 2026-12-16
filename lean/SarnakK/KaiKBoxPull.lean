module

public import SarnakK.KaiKBoxPair
public import SarnakK.KaiKBoxUndilate

/-!
# Pulling polynomials and comparison balls through prime multiplication
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw PrimeTransfer Filter MvPolynomial Horizontal

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "G" => 𝓞 K

local notation "J" => Fin dK
local notation "V" => (Fin dK → ℝ)

def timePull (e : Coordinates K) (p : G) (P : MvPolynomial J ℝ) :=
  bind₁ (fun i => MvPolynomial.map (Int.castRingHom ℝ) (timeVariables e p i)) P

theorem timePull_degree (e : Coordinates K) (p : G) (P : MvPolynomial J ℝ) :
    (timePull e p P).totalDegree ≤ P.totalDegree := by
  let v (i : J) := MvPolynomial.map (Int.castRingHom ℝ) (timeVariables e p i)
  have h (i) : (v i).totalDegree ≤ 1 := Finset.sup_le fun _ hm =>
    (le_totalDegree (support_map_subset (Int.castRingHom ℝ) (timeVariables e p i) hm)).trans
      (timeVariables_degree e p i)
  exact (substitution_degree v h P).trans_eq (Nat.mul_one _)

theorem timePull_eval (e : Coordinates K) (p : G) (P : MvPolynomial J ℝ) (x : V) :
    eval x (timePull e p P) = eval (timeMul e p x) P := by
  rw [timePull, substitution_eval]
  refine congrArg (fun y => eval y P) (funext fun i => ?_)
  rw [eval_map]
  exact timeVariables_eval e p x i

/-- Every point of either pullback window lies in the comparison ball
around the selected cube. The input constant can absorb enlargement of
the observation windows. -/
theorem comparison_radius (e : Coordinates K) (c : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    ∀ᶠ D : ℕ in atTop, ∀ {A : Hecke.BallSupply K} {Q l : ℕ} {H : ℝ}
      {p m : G} {x y : V}, 0 < Q → p ∈ A.T Q → H/Q ≤ (D:ℝ)^c*l →
      ‖timeMul e p (rawTime e m) - x‖ ≤ β*H → ‖timeMul e p y - x‖ ≤ β*H →
      ‖y-rawTime e m‖ ≤ (D:ℝ)^(c+1)*l := by
  obtain ⟨T,hT⟩ := timeMul_extension e
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*‖T‖*β))] with D hD
  intro A Q l H p m x y hQ hp hl hm hy
  have hp₀ : p ≠ 0 := fun he => (A.bounds Q p hp).1.ne_zero
    (by rw [he, Ideal.span_singleton_eq_bot.mpr rfl]; rfl)
  have h := dyadic_inverse_bound T hT hQ hp₀ (A.scaled Q p hp) (y-rawTime e m)
  rw [map_sub, show timeMul e p y - timeMul e p (rawTime e m) =
    (timeMul e p y - x) - (timeMul e p (rawTime e m) - x) by abel] at h
  apply le_of_mul_le_mul_left _ (show 0 < (Q:ℝ) by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add hy hm)) (show 0 ≤ 2*‖T‖ by positivity)).trans ?_)
  have hq : 0 < (Q:ℝ) := by positivity
  have he := (div_le_iff₀ hq).mp hl
  calc
    _ = 4*‖T‖*β*H := by ring
    _ ≤ (D:ℝ)*((D:ℝ)^c*l*Q) := by
      have hu : 4*‖T‖*β ≤ (D:ℝ) := hD
      exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*‖T‖*β)).trans
        (mul_le_mul_of_nonneg_right hu (by positivity))
    _ = _ := by rw [pow_succ]; ring

end SarnakK.PrimeTransfer.MarkGraph
