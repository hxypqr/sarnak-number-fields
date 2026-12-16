module

public import SarnakK.MixedKHarmonics

/-!
# Turning an additive resonance on displacements into a multiplicative packet

The logarithm uses the oriented displacement T log(q y / (p x)).
The character is rounded only once. Powers and all edge labels use
that same character.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

variable {R : ArchPeriod K} {χ : R.Torus →ₜ* Circle}
  {a u : Fin (Module.finrank ℚ K) → ℝ} {δ ρ Y C W ε η T B L : ℝ} {P : ℕ}
  {Z Q : Finset (𝓞 K)} {E F : Arcs Z Q}

def rounding (R : ArchPeriod K) := 1+8/R.step

theorem rounding_pos (R : ArchPeriod K) : 0 < R.rounding := by
  have := R.pos
  unfold rounding
  positivity

def Displaced (R : ArchPeriod K) (F : Arcs Z Q)
    (Δ : ((↥Z × ↥Q) × (↥Z × ↥Q)) → J → ℝ) (T B : ℝ) : Prop :=
  ∀ x y p q, ((x,q),(y,p)) ∈ F →
    ∃ z : Vˣ, R.project z =
        (R.point y.val * R.point q.val) / (R.point x.val * R.point p.val) ∧
      T • logCoord z = Δ ((x,q),(y,p)) ∧ ‖logCoord z‖ ≤ B/T

theorem rounded_error (h : ‖(2*Real.pi*T) • u - a‖ ≤ R.rounding)
    (z : Vˣ) (hz : ‖logCoord z‖ ≤ B/T) :
    |2*Real.pi * pair u (T • logCoord z) - pair a (logCoord z)| ≤
      (dK:ℝ)*(R.rounding*(B/T)) := by
  rw [show 2*Real.pi * pair u (T • logCoord z) - pair a (logCoord z) =
    pair ((2*Real.pi*T) • u - a) (logCoord z) by
      unfold pair
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
      ring]
  have hs : ∀ j, |((2*Real.pi*T) • u - a) j * logCoord z j| ≤ R.rounding*(B/T) := by
    intro j
    have h₁ := (norm_le_pi_norm _ j).trans h
    have h₂ := (norm_le_pi_norm _ j).trans hz
    rw [Real.norm_eq_abs] at h₁ h₂
    rw [abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) R.rounding_pos.le
  simpa only [pair,Fintype.card_fin] using sum_bound _ _ hs

theorem phase_error (z : ℤ) (s v w : ℝ) (h : |s + v - z| ≤ η)
    (hv : |2*Real.pi*v-w| ≤ L) :
    ‖(Circle.exp (2*Real.pi*s+w):ℂ)-1‖ ≤ 2*Real.pi*η+L := by
  have he : ‖(Circle.exp (2*Real.pi*s+w):ℂ)-1‖ ≤ |2*Real.pi*s+w-2*Real.pi*z| := by
    simpa only [Circle.exp_two_pi_mul_int,Circle.coe_one] using
      exp_dist (2*Real.pi*s+w) (2*Real.pi*z)
  apply he.trans
  rw [show 2*Real.pi*s+w-2*Real.pi*z =
    2*Real.pi*(s+v-z)-(2*Real.pi*v-w) by ring]
  refine (abs_sub _ _).trans (add_le_add ?_ hv)
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

def vertexPhase (χ : R.Torus →ₜ* Circle) (b : ↥Z → ℝ) (x : ↥Z) :=
  χ (R.point x.val) / Circle.exp (2*Real.pi*b x)

theorem phase_identity (h : HasRow χ a) (b : ↥Z → ℝ)
    (x y : ↥Z) (p q : ↥Q) (z : Vˣ)
    (hz : R.project z = (R.point y.val * R.point q.val) / (R.point x.val * R.point p.val)) :
    vertexPhase χ b x * χ (R.point p.val) / (vertexPhase χ b y * χ (R.point q.val)) =
      (Circle.exp (2*Real.pi*(b x - b y) + pair a (logCoord z)))⁻¹ := by
  unfold vertexPhase
  rw [Circle.exp_add,← h z,hz,map_div χ,map_mul χ,map_mul χ,mul_sub,Circle.exp_sub]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  apply Circle.ext
  simp only [Circle.coe_mul,Circle.coe_inv]
  ring

variable {Δ : ((↥Z × ↥Q) × (↥Z × ↥Q)) → Fin (Module.finrank ℚ K) → ℝ}

theorem Displaced.aligned (hd : R.Displaced F Δ T B) (h : HasRow χ a)
    (hr : ‖(2*Real.pi*T) • u - a‖ ≤ R.rounding) (b : ↥Z → ℝ)
    (hb : ∀ e ∈ F, ∃ k : ℤ, |b e.1.1 - b e.2.1 + pair u (Δ e) - k| ≤ η)
    (x y : ↥Z) (p q : ↥Q) (he : ((x,q),(y,p)) ∈ F) :
    ‖(((vertexPhase χ b x * χ (R.point p.val)) /
      (vertexPhase χ b y * χ (R.point q.val)) : Circle):ℂ) - 1‖ ≤
      2*Real.pi*η + (dK:ℝ)*(R.rounding*(B/T)) := by
  obtain ⟨z,hz,hz',hz''⟩ := hd x y p q he
  obtain ⟨k,hk⟩ := hb _ he
  rw [phase_identity h b x y p q z hz,← one_div,circle_distance,Circle.coe_one,norm_sub_rev]
  rw [← hz'] at hk
  exact phase_error _ _ _ _ hk (rounded_error hr z hz'')

end SarnakK.PrimeTransfer.ArchPeriod
