module

public import SarnakK.PlaneKJet
public import SarnakK.PlaneKInverse
public import SarnakK.RowSignRational

/-!
# Smooth logarithmic lifts of rationally corrected scalar trajectories
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open scoped ContDiff
open OrdinaryLaw SimLift MvPolynomial Flatten

theorem expValue_smooth (K : Type) [Field K] [NumberField K] :
    ContDiff ℝ ∞ (expValue K) := by
  unfold expValue
  refine ContDiff.prodMk (contDiff_pi.mpr fun i => ?_) (contDiff_pi.mpr fun i => ?_)
  · exact Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ => ℝ) _)
  exact Complex.contDiff_exp.comp (((Complex.ofRealCLM.contDiff).comp
    (contDiff_apply ℝ (fun _ => ℝ) _)).add (((Complex.ofRealCLM.contDiff).comp
    (contDiff_apply ℝ (fun _ => ℝ) _)).mul contDiff_const))

theorem chartTime_smooth (e : Coordinates K) (z : 𝓞 K) (Y : ℝ) :
    ContDiff ℝ ∞ (chartTime e z Y) := by
  have h : ContDiff ℝ ∞ (fun u : J → ℝ => Y⁻¹ • u) := by fun_prop
  exact (arch_time_coordinates e).choose.contDiff.comp
    (contDiff_const.mul ((expValue_smooth K).comp h))

theorem smooth_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Type} [Fintype σ] (P : MvPolynomial σ ℝ)
    {f : E → σ → ℝ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun u => eval (f u) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (contDiff_pi.mp h _)

def liftedPhase (e : Coordinates K) (z : 𝓞 K) (Y : ℝ) (P : MvPolynomial J ℝ)
    (u : J → ℝ) : ℝ := 2 * Real.pi * eval (chartTime e z Y u) P

def liftedJet (e : Coordinates K) (z : 𝓞 K) (Y : ℝ) (P : MvPolynomial J ℝ) : Jet J J :=
  gradientJet (liftedPhase e z Y P)

theorem liftedPhase_smooth (e : Coordinates K) (z : 𝓞 K) (Y : ℝ) (P : MvPolynomial J ℝ) :
    ContDiff ℝ ∞ (liftedPhase e z Y P) :=
  contDiff_const.mul (smooth_eval P (chartTime_smooth e z Y))

theorem liftedJet_along (e : Coordinates K) (z : 𝓞 K) (Y : ℝ) (P : MvPolynomial J ℝ)
    (d : ℕ) : Along (liftedJet e z Y P) d :=
  gradientJet_along (liftedPhase_smooth e z Y P) d

theorem corrected_of_rational {e : Coordinates K} {z : 𝓞 K} {I : Set (𝓞 K)}
    {P U R : MvPolynomial J ℝ} {Q : MvPolynomial J ℤ} {l : ℤ} {Y : ℝ} {m E : ℕ}
    (hi : ChartInverse e z I Y) (hu : U = C (l:ℝ)*P) (hm : 0 < m) (hE : m ≤ E)
    (hr : C (m:ℝ)*R = realPoly Q) :
    Corrected e z I P l Y E (liftedJet e z Y (U-R)) := by
  refine ⟨m,Q,liftedPhase e z Y (U-R),hm,hE,
    gradientJet_gradient (liftedPhase_smooth ..),?_⟩
  intro n hn
  have he := congrArg (eval (rawTime e n)) hr
  rw [map_mul,eval_C,realPoly_eval,show eval₂Hom (Int.castRingHom ℝ) (rawTime e n) Q =
    (eval (e n) Q:ℝ) from Horizontal.cast_eval Q (e n)] at he
  rw [liftedPhase,hi n hn,hu,map_sub,map_mul,eval_C,← he,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  ring

end SarnakK.PrimeTransfer.ArchPeriod
