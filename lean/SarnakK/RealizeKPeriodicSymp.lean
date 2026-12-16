module

public import SarnakK.RealizeKPeriodicModel

/-!
# The fixed horizontal form of bracket quadratics

The form is the standard integral symplectic form, independent of all
real coefficients, all twists, and the center of the chart.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ}
  {χ : Fin r → AddChar G ℂ} {ρ : ℝ}

def dotForm (r : ℕ) : Form r :=
  ∑ i, (LinearMap.proj i).smulRight (LinearMap.proj i)

theorem dot_eval (v w : V r) : dotForm r v w = dot v w := by
  simp only [dotForm,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    LinearMap.smul_apply,smul_eq_mul,dot]

def symp (r : ℕ) : Form (r+r) :=
  ((dotForm r).comp (fstLin r r)).compl₂ (sndLin r r) -
    ((dotForm r).comp (sndLin r r)).compl₂ (fstLin r r)

theorem symp_eval (v w : V (r+r)) :
    symp r v w = dot (fstLin r r v) (sndLin r r w) - dot (fstLin r r w) (sndLin r r v) := by
  rw [symp,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.compl₂_apply,
    LinearMap.compl₂_apply,LinearMap.comp_apply,LinearMap.comp_apply,dot_eval,dot_eval]
  simp only [dot,mul_comm]

theorem symp_bound (v w : V (r+r)) :
    |symp r v w| ≤ ((r+r:ℕ):ℝ) * (‖v‖*‖w‖) := by
  rw [symp_eval,Nat.cast_add,add_mul]
  refine (abs_sub ..).trans (add_le_add ((dot_bound _ _).trans ?_) ((dot_bound _ _).trans ?_))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul (fst_norm _) (snd_norm _)
      (norm_nonneg _) (norm_nonneg _)) (by positivity)
  rw [mul_comm ‖v‖]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (fst_norm _) (snd_norm _)
    (norm_nonneg _) (norm_nonneg _)) (by positivity)

def Wave.freq (W : Wave G r) := Fin.append W.χ (vertical W.χ W.Q)

def price (r : ℕ) : ℝ := 8*((r:ℝ)*(r+1))+4

theorem Wave.models (W : Wave G r) : Models W.freq (symp r) (price r) W.value := by
  refine ⟨W.bound,symp_bound,ratio W.χ W.Q,fun t u => ?_,?_⟩
  · simp only [Wave.freq,symp_eval,fst_logs,snd_logs,ratio,atChar_apply,← carry_skew,phase_sub]
  intro ρ t ht j hj
  have h₁ := (fst_norm (r := r) (s := r) _).trans ht
  have h₂ := (snd_norm (r := r) (s := r) _).trans ht
  rw [Wave.freq,fst_logs] at h₁
  rw [Wave.freq,snd_logs] at h₂
  rw [show price r * ρ = scale r ρ by unfold price scale; ring]
  exact W.translates h₁ h₂ j hj

theorem wave_parallelogram (W : G → Wave G r) (d k h : G) :
    Models (Fin.append (Fin.append (W (h+k+d)).freq (W (h+k)).freq)
      (Fin.append (W (h+d)).freq (W h).freq))
      (minus (minus (symp r) (symp r)) (minus (symp r) (symp r)))
      (4 * price r) (parallelogram (fun h => (W h).value) d k h) := by
  rw [show 4*price r = price r + price r + (price r + price r) by ring]
  exact (((W (h+k+d)).models.sub (W (h+k)).models).slide (-k)).sub
    ((W (h+d)).models.sub (W h).models)

end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
