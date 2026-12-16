module

public import SarnakK.RealizeKPeriodicWave

/-!
# Small translations expose horizontal Fourier coefficients

Each translated test is close to the original test multiplied by a
fixed character power and a unit scalar. The error has no dependence
on the size of the quadratic coefficients.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ}
  {χ : Fin r → AddChar G ℂ} {ρ : ℝ}
variable {Q : Form r} {t x : G} {v w : V r}


theorem mul_dist {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a*b-c*d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  rw [show a*b-c*d = (a-c)*d + a*(b-d) by ring]
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hd)
    (mul_le_of_le_one_left (norm_nonneg _) ha)

theorem core_translate {u : V r} {a E : ℝ} (hv : ‖v‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2)
    (hu : ‖u‖ ≤ 1/8) (he : ∀ i, Torus.phase (w i) = Torus.phase (v i + u i))
    (ha : |polar Q v u - a| ≤ E) :
    ‖core Q w - core Q v * Torus.phase a * Torus.phase (Q u u)‖ ≤ 8*E + 4*‖u‖ := by
  by_cases hs : ‖v‖ ≤ 1/4 ∨ ‖w‖ ≤ 1/4
  · have h := logs_translate hv hw hu he hs
    have hh := mul_dist (Torus.phase_norm (Q w w)).le
      (b := tent (1/4) w) (c := Torus.phase (Q v v + Q u u + a))
      (tent_norm (by norm_num : (0:ℝ)<1/4) v)
    have hz : core Q v * Torus.phase a * Torus.phase (Q u u) =
        Torus.phase (Q v v + Q u u + a) * tent (1/4) v := by
      rw [Torus.phase_add,Torus.phase_add,core]
      ring
    rw [hz]
    refine hh.trans (add_le_add ((Torus.phase_lip _ _).trans ?_)
      ((tent_lip (by norm_num) _ _).trans ?_))
    · rw [h,polar_identity,add_sub_add_left_eq_sub]
      exact mul_le_mul_of_nonneg_left ha (by norm_num)
    rw [h,add_sub_cancel_left]
    norm_num
  push Not at hs
  simp only [core,tent_support (by norm_num : (0:ℝ)<1/4) _ hs.1.le,
    tent_support (by norm_num : (0:ℝ)<1/4) _ hs.2.le,mul_zero,zero_mul,sub_self,norm_zero]
  have := (abs_nonneg _).trans ha
  positivity

def scale (r : ℕ) (ρ : ℝ) := 8*((r:ℝ)*((r:ℝ)*ρ+ρ))+4*ρ

def ratio (χ : Fin r → AddChar G ℂ) (Q : Form r) (t : G) :=
  atChar χ (carry χ Q t)

theorem core_powers (hχ : ‖logs χ t‖ ≤ ρ) (hQ : ‖logs (vertical χ Q) t‖ ≤ ρ)
    (j : ℕ) (hj : (j:ℝ)*ρ ≤ 1/8) (x : G) :
    ‖core Q (logs χ (x + j • t)) - core Q (logs χ x) * (j • ratio χ Q t) x *
      Torus.phase (Q ((j:ℝ) • logs χ t) ((j:ℝ) • logs χ t))‖ ≤ (j:ℝ) * scale r ρ := by
  let u := (j:ℝ) • logs χ t
  have hu : ‖u‖ ≤ (j:ℝ)*ρ := by
    rw [show u = _ from rfl,norm_smul,Real.norm_eq_abs,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hχ (by positivity)
  have he (i : Fin r) :
      Torus.phase (logs χ (x + j • t) i) = Torus.phase (logs χ x i + u i) := by
    simp only [u,Pi.smul_apply,smul_eq_mul,Torus.phase_add,phase_pow,logs,angle_phase,
      AddChar.map_add_eq_mul,AddChar.map_nsmul_eq_pow]
  have hp := polar_error hχ hQ ((logs_half χ x).trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have ha : |polar Q (logs χ x) u - (j:ℝ)*pairInt (logs χ x) (carry χ Q t)| ≤
      (j:ℝ) * ((r:ℝ)*((r:ℝ)*ρ+ρ)) := by
    rw [show u = _ from rfl,map_smul,smul_eq_mul,← mul_sub,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  rw [AddChar.nsmul_apply,ratio,atChar_apply,← phase_pow]
  apply le_trans (core_translate (logs_half ..) (logs_half ..) (hu.trans hj) he ha)
  unfold scale
  linarith

theorem Wave.translates (W : Wave G r) (hχ : ‖logs W.χ t‖ ≤ ρ)
    (hQ : ‖logs (vertical W.χ W.Q) t‖ ≤ ρ) (j : ℕ) (hj : (j:ℝ)*ρ ≤ 1/8) :
    Translates W.value ((j:ℝ)*scale r ρ) (j • t) (j • ratio W.χ W.Q t) := by
  let a := j • ratio W.χ W.Q t
  let u := (j:ℝ) • logs W.χ t
  let z := Torus.phase (W.Q u u)
  refine ⟨z * W.twist (j • t) * a (-W.origin),?_ ,fun x => ?_⟩
  · simp only [norm_mul,z,Torus.phase_norm,AddChar.norm_apply,mul_one]
  have hx := core_powers hχ hQ j hj (x-W.origin)
  rw [show W.value (x + j • t) - W.value x * a x * (z * W.twist (j • t) * a (-W.origin)) =
    (core W.Q (logs W.χ (x-W.origin + j • t)) - core W.Q (logs W.χ (x-W.origin)) *
      a (x-W.origin) * z) * W.twist (x-W.origin + j • t) by
        rw [Wave.value,Wave.value,add_sub_right_comm,W.twist.map_add_eq_mul,
          sub_eq_add_neg x W.origin,a.map_add_eq_mul]
        ring,norm_mul,AddChar.norm_apply,mul_one]
  exact hx

end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
