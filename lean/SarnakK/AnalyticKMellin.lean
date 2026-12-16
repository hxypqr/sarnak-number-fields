module

public import SarnakK.AnalyticKCompletion
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq

/-! # Mellin bounds for theta pairs on a whole vertical strip -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField Set Filter Topology MeasureTheory
open scoped Classical

/-- The sum of the endpoint weights majorizes every weight in the strip,
regardless of the imaginary part. -/
theorem mellin_uniform {f : ℝ → ℂ} (h : ∀ z, MellinConvergent f z) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, -2 ≤ z.re → z.re ≤ 4 → ‖mellin f z‖ ≤ A := by
  let W (s : ℂ) (x : ℝ) := (x:ℂ)^(s-1) • f x
  let B (x : ℝ) := ‖W (-2) x‖ + ‖W 4 x‖
  have hb : IntegrableOn B (Ioi 0) := (h (-2)).norm.add (h 4).norm
  refine ⟨∫ x : ℝ in Ioi 0, B x,integral_nonneg (fun x => add_nonneg
    (norm_nonneg _) (norm_nonneg _)),fun z hz hz' => ?_⟩
  refine (norm_integral_le_integral_norm (W z) (μ:=volume.restrict (Ioi 0))).trans ?_
  apply integral_mono_ae (h z).norm hb
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  have hx' : 0 < x := hx
  change ‖W z x‖ ≤ B x
  have hW (s : ℂ) : ‖W s x‖ = x^(s.re-1) * ‖f x‖ := by
    simp only [W,norm_smul,norm_cpow_eq_rpow_re_of_pos hx',sub_re,one_re]
  rcases le_total x 1 with h₁ | h₁
  · refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg (W 4 x)))
    rw [hW,hW]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hx' h₁ (by simpa)) (norm_nonneg _)
  refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg (W (-2) x)))
  rw [hW,hW]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le h₁ (by simpa)) (norm_nonneg _)

theorem theta_part_strip (T : WeakFEPair ℂ) (t : ℝ) :
    QuadraticStrip (fun z => T.Λ₀ (z-(t:ℂ)*I)) := by
  have hm (s : ℂ) : MellinConvergent T.f_modif s :=
    (T.isStrongFEPair_toStrongFEPair.hasMellin s).1
  obtain ⟨A,hA,h⟩ := mellin_uniform hm
  refine ⟨A,0,hA,le_rfl,fun z hz => ?_⟩
  rw [zero_mul,Real.exp_zero,mul_one]
  have hr : (z-(t:ℂ)*I).re = z.re := by simp
  exact h _ (by linarith [hz.1]) (by linarith [hz.2])

theorem QuadraticStrip.const (a : ℂ) : QuadraticStrip (fun _ => a) := by
  refine ⟨‖a‖,0,norm_nonneg _,le_rfl,fun z _ => ?_⟩
  simp

theorem QuadraticStrip.shift (a : ℂ) : QuadraticStrip (fun z => z-a) := by
  have h : QuadraticOrder (fun z => z) := by
    refine ⟨1,zero_le_one,fun z => ?_⟩
    rw [one_mul]
    exact le_trans (by nlinarith [norm_nonneg z]) (Real.add_one_le_exp _)
  simpa only [sub_eq_add_neg] using (h.translate (-a)).strip

theorem QuadraticStrip.add {f g : ℂ → ℂ} (hf : QuadraticStrip f) (hg : QuadraticStrip g) :
    QuadraticStrip (fun s => f s + g s) := by
  obtain ⟨A,B,hA,hB,h⟩ := hf
  obtain ⟨C,D,hC,hD,k⟩ := hg
  refine ⟨A+C,B+D,by positivity,by positivity,fun z hz => ?_⟩
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((h _ hz).trans ?_) ((k _ hz).trans ?_))
  · gcongr
    exact le_add_of_nonneg_right hD
  gcongr
  exact le_add_of_nonneg_left hB

theorem QuadraticStrip.sub {f g : ℂ → ℂ} (hf : QuadraticStrip f) (hg : QuadraticStrip g) :
    QuadraticStrip (fun s => f s - g s) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((QuadraticStrip.const (-1)).mul hg)

end SarnakK.Hecke
