module

public import SarnakK.RaisingBridgeKernelModel
public import SarnakK.RaisingBridgeRegularCommon

/-!
# Exclusion of genuine integer horizontal relations

The dimension drop now uses only a nonzero integer horizontal polynomial,
a bounded integer denominator and a uniform approximation on a real box.
No separate flow or subgroup datum is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open OrdinaryLaw PowerPath

namespace KernelChart

def Threshold (r s D : ℕ) := Ready r s D ∧ (line_bound s).choose ≤ D

theorem threshold (r s : ℕ) : ∀ᶠ D : ℕ in atTop, Threshold r s D := by
  have h : Tendsto (fun D : ℕ => (D:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (s+1),
    eventually_ge_atTop ((s+1)^((r+1)+(r+1))),eventually_ge_atTop (heightThreshold r s),
    eventually_ge_atTop (kernelOrder s+1),eventually_ge_atTop ((kernelOrder s+1)^(r+r)),
    h.eventually (eventually_ge_atTop (lipConstant r s)),
    h.eventually (eventually_ge_atTop (globalConstant s)),
    h.eventually (eventually_ge_atTop (line_bound s).choose)] with
    D hD hs hc h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨⟨hD,hs,hc,h₁,h₂,h₃,h₄,h₅⟩,h₆⟩

end KernelChart

def lineExponent (s : ℕ) := sampleCost s + 3

variable {e : Coordinates K} {p : Presentation} {M : Realization p} {r s D d t F E : ℕ}

theorem HorizontalForm.window_model (hM : NilSize M t F) (hr : p.dim = r+1)
    (ht : KernelChart.Threshold r t F) (hE : F^(lineExponent t) ≤ E)
    (w : HorizontalForm M t F) {z : 𝓞 K} {R : ℝ}
    {g : Fin p.dim → MvPolynomial (Fin dK) ℝ} (hg : ∀ i, (g i).totalDegree ≤ t)
    (hd : 0 < d) (hd' : d ≤ F)
    (hrel : Horizontal.Relation t (fun x => w.value (M.law.coord.symm (coords g x)))
      (Metric.closedBall (rawTime e z) R) d F) :
    ∃ U : NormalLine M t E,
      Nonempty (KernelModel U r (Pivot.modelOrder r t) (E^Pivot.modelOrder r t)) ∧
      HorizontalWindow U e z R (fun n => coords g (rawTime e n)) := by
  obtain ⟨j,hj⟩ := w.pivot_exists hM
  have hf : 1 ≤ F := le_trans (by decide) ht.1.two
  have he : F ≤ E := (Nat.le_self_pow (by unfold lineExponent; omega) F).trans hE
  have hc : (t+1)^(p.dim+p.dim) ≤ F := by rw [hr]; exact ht.1.card
  have hlip (x : ℝ) (hx : |x| ≤ 1) :
      p.L * ‖M.law.coord (line M j x)‖ ≤ E * |x| := by
    have he' : F^(sampleCost t+2) ≤ E := (Nat.pow_le_pow_right hf (Nat.le_succ _)).trans hE
    exact ((line_bound t).choose_spec.2 hM (by exact_mod_cast hf)
      (by exact_mod_cast hc) ht.2 j x hx).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast he') (abs_nonneg _))
  have hz : d*(w.coefficient j).natAbs ≤ E := by
    have hc' : (t+1)^p.dim ≤ F :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)).trans hc
    refine (Nat.mul_le_mul hd' (w.coefficient_bound hM hc' j)).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right hf (Nat.le_add_left _ _)).trans hE
  refine ⟨_,hj.model hM hr ht.1 he hlip,w.normalized_window j hj.active hM hlip hg hd hz ?_⟩
  obtain ⟨Q,hQ,hh⟩ := hrel
  exact ⟨Q,hQ,fun x hx => (hh x hx).trans (Nat.cast_le.mpr he)⟩

def NoHorizontalFamily (e : Coordinates K) (f : 𝓞 K → ℂ)
    (L X H β c : ℝ) (r s D t F : ℕ) : Prop :=
  ∃ (p : Presentation) (M : Realization p), p.dim = r+1 ∧ NilSize M s D ∧
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → 𝓞 K) (I : ι → Set (𝓞 K)) (k : ℕ),
    k ≤ D ∧ CutWindows e x I L X H β c k ∧
    ∃ (ψ : ι → 𝓞 K → ℂ) (Z : ι → Space p.dim → ℂ)
      (g : ι → Fin p.dim → MvPolynomial (Fin dK) ℝ),
      WindowPeriod ψ D ∧ (∀ j, p.chart.Observable p.L (Z j)) ∧
      (∀ j i, (g j i).totalDegree ≤ s) ∧
      (∀ j, ∀ w : HorizontalForm M t F, ∀ d : ℕ, 0 < d → d ≤ F →
        ¬Horizontal.Relation t (fun y => w.value (M.law.coord.symm (coords (g j) y)))
          (Metric.closedBall (rawTime e (x j)) (β*H)) d F) ∧
      X^dK/(2*D) ≤ windowTotal I L X f ψ (fun j n => Z j (coords (g j) (rawTime e n)))

theorem RegularCommonFamily.exclude {f : 𝓞 K → ℂ} {L X H β c : ℝ}
    (h : RegularCommonFamily e f L X H β c r s D t (HorizontalForm.Pivot.modelOrder r t) E)
    (ht : s ≤ t) (hd : D ≤ F) (hs : KernelChart.Threshold r t F)
    (he : F^lineExponent t ≤ E) : NoHorizontalFamily e f L X H β c r s D t F := by
  obtain ⟨p,M,hp,hM,ι,inst,x,I,k,hk,hw,ψ,Z,u,hψ,hZ,hu,hh,hc⟩ := h
  choose g hg heq using fun j => latticeTrajectory_iff.mp (hu j)
  have hu' : u = fun j n => coords (g j) (rawTime e n) := funext fun j => funext (heq j)
  rw [hu'] at hh hc
  refine ⟨p,M,hp,hM,ι,inst,x,I,k,hk,hw,ψ,Z,g,hψ,hZ,hg,?_,hc⟩
  intro j w d hd₁ hd₂ hrel
  obtain ⟨U,hU,hwin⟩ := HorizontalForm.window_model (hM.mono ht hd) hp hs he w
    (fun i => (hg j i).trans ht) hd₁ hd₂ hrel
  exact hh j U hU hwin

end SarnakK.PrimeTransfer
