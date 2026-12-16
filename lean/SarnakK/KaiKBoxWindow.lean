module

public import SarnakK.KaiKBoxParameter

/-!
# Two-step polynomial comparisons on the original windows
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

open SimLift MarkWave.Lifting MixedCentral TwoStep

private theorem intFn_neg {ι : Type} {s : ℕ} {f : (ι → ℝ) → ℝ} (hf : IntFn s f) :
    IntFn s (fun t => - f t) := by
  obtain ⟨P,hP,he⟩ := hf
  exact ⟨-P,by simpa using hP,fun t => by simp [he,intEval]⟩

theorem CubeComparison.symm {e : Coordinates K} {r : ℕ} {L : SkewLaw r}
    {g k : V → (Fin r → ℝ) × ℝ} {p q m : G} {d l D s N : ℕ} {B : ℝ}
    (h : CubeComparison e L g k p q m d l D s N B) :
    CubeComparison e L k g q p m d l D s N B := by
  obtain ⟨ε,γ,hc,he,hg⟩ := h
  refine ⟨fun t => inverse (ε t),fun t => inverse (γ t),TwoStep.reverse L.alt hc,
    small_inverse he,?_,?_⟩
  · intro i
    simpa only [Function.comp_apply,amplify,inverse,smul_neg,Pi.neg_apply] using
      intFn_neg (hg.1 i)
  · simpa only [Function.comp_apply,amplify,inverse,mul_neg] using intFn_neg hg.2

private theorem parameter_bound (e : Coordinates K) {d l D : ℕ}
    (hd : 0 < d) (hl : 0 < l) (hD : 2 ≤ D) {m : G} {x : V}
    (hx : ‖x - rawTime e m‖ ≤ (D:ℝ)^12*l) :
    originalParameter e m d x ∈ Metric.closedBall (0 : V) ((D:ℝ)^13*l) := by
  have hd' : (1:ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hd₀ := zero_lt_one.trans_le hd'
  have hl' : (1:ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have hD' : (2:ℝ) ≤ D := by exact_mod_cast hD
  have hU : (1:ℝ) ≤ (D:ℝ)^12*l :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hl'
  have hf : ‖rawTime e (firstPoint e)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    change ‖(e (firstPoint e) i:ℝ)‖ ≤ 1
    simp [firstPoint]
  rw [Metric.mem_closedBall,dist_zero_right,originalParameter,map_sub,
    ← nsmul_eq_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, sub_sub_eq_add_sub,
    add_sub_right_comm,smul_add,inv_smul_smul₀ hd₀.ne']
  refine (norm_add_le _ _).trans ((add_le_add (b := (D:ℝ)^12*l) ?_ hf).trans ?_)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd₀)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hd')).trans hx
  · rw [show (D:ℝ)^13*l = (D:ℝ)*(D^12*l) by ring]
    exact (show (D:ℝ)^12*l + 1 ≤ 2*(D^12*l) by linarith).trans
      (mul_le_mul_of_nonneg_right hD' (by positivity))

/-- For a subcube on a graph edge the small error remains bounded
throughout the original window. Reverse the cube comparison before
applying this theorem for the opposite orientation. -/
theorem restore_window (e : Coordinates K) :
    ∀ᶠ D : ℕ in atTop, ∀ {A : Hecke.BallSupply K} {r : ℕ} {L : SkewLaw r}
      {g k : V → (Fin r → ℝ) × ℝ} {p q m z : G} {d l v Q s N : ℕ} {B : ℝ},
      0 < Q → p ∈ A.T Q → 0 < d → 0 < l → (v:ℝ)/Q ≤ (D:ℝ)^11*l →
      p*m-z ∈ cube e v → CubeComparison e L g k p q m d l D s N B →
      ∃ E R : V → (Fin r → ℝ) × ℝ,
        Compares L.B (g ∘ timeMul e p) (k ∘ timeMul e q) E R ∧
        Small {t | ‖timeMul e p t - rawTime e z‖ ≤ v} B E ∧
        IntegralPair s (amplify (d^s*N) ∘ R) := by
  filter_upwards [comparison_radius e 11 1 zero_le_one,eventually_ge_atTop 2] with D hr hD
  intro A r L g k p q m z d l v Q s N B hQ hp hd hl hv hm h
  obtain ⟨ε,γ,hc,he,hg⟩ := h
  refine ⟨ε ∘ originalParameter e m d,γ ∘ originalParameter e m d,
    ?_,?_,original_pair e m hd hg⟩
  · intro x
    have h' := hc (originalParameter e m d x)
    simp only [cubeParameter_original e m hd] at h'
    exact h'
  · intro x hx
    refine he _ (parameter_bound e hd hl hD (hr (A := A) (x := rawTime e z) hQ hp hv ?_ ?_))
    · rw [one_mul,timeMul_raw,← map_sub]
      exact cube_raw e hm
    · rw [one_mul]
      exact hx

end SarnakK.PrimeTransfer.MarkGraph
