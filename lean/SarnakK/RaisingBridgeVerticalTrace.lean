module

public import SarnakK.RaisingBridgeVerticalAtom
public import SarnakK.RaisingBridgeFourier

/-!
# Polynomial Lipschitz bounds on the central circle
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open PowerPath MarkWave.Lifting

variable {p : Presentation} {M : Realization p} {s D r : ℕ}

open MeasureTheory AddCircle Vertical
open scoped ComplexConjugate

local notation "𝕋" => AddCircle (1:ℝ)
local notation "mC" => @haarAddCircle 1 inferInstance

namespace VerticalLine
variable {c : VerticalLine M s D} {L : ℝ} {F : Space p.dim → ℂ}

open KernelGrowth

def Slope (c : VerticalLine M s D) (L : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ 1 → p.L * ‖M.law.coord (c.line.z t)‖ ≤ L * |t|

def lipPower (s : ℕ) := curveHeight s + 2

theorem slope_bound (c : VerticalLine M s D) (h : Good M s D)
    (hc : (integer_modulus s).choose ≤ D) : c.Slope ((D:ℝ)^lipPower s) := by
  obtain ⟨hp,hm⟩ := (integer_modulus s).choose_spec
  intro t ht
  let B := (D:ℝ)^curveHeight s
  have hb : 0 ≤ B := by unfold B; positivity
  have hv : ‖M.law.coord (c.line.z t)‖ ≤ (integer_modulus s).choose*B*|t| := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hh (n : ℕ) (hn : n ≤ s) : |(c.flow.P i).eval (n:ℝ)| ≤ B := by
      rw [← c.flow.coord,c.flow.nat,← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans (h.power_size c.small hn)
    have hx := hm _ ((c.flow.degree i).trans (c.size.weight i)) B hb hh t ht
    rw [← c.flow.coord,← c.flow.coord,c.flow.zero,c.size.identity,Pi.zero_apply,sub_zero] at hx
    exact hx
  refine (mul_le_mul c.size.lip hv (norm_nonneg _) (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc hb) (abs_nonneg _)) (Nat.cast_nonneg D)).trans_eq ?_
  unfold B lipPower
  rw [pow_add]
  ring

def trace (c : VerticalLine M s D) (F : Space p.dim → ℂ) (x : M.G) (t : 𝕋) : ℂ :=
  F (M.law.coord (x*c.line.z (equivIco 1 0 t).val))

theorem trace_real (c : VerticalLine M s D) (hF : p.chart.Observable p.L F) (x : M.G) (t : ℝ) :
    c.trace F x (t:𝕋) = F (M.law.coord (x*c.line.z t)) := by
  let u := (equivIco 1 0 (t:𝕋)).val
  have he : ((u-t:ℝ):𝕋) = 0 := by
    rw [coe_sub,show (u:𝕋) = (t:𝕋) from coe_equivIco,sub_self]
  obtain ⟨n,hn⟩ := (coe_eq_zero_iff _).mp he
  rw [zsmul_eq_mul,mul_one] at hn
  have hu : u = t+n := by linarith only [hn]
  change F (M.law.coord (x*c.line.z u)) = _
  rw [hu,c.line.add,← mul_assoc,M.invariant hF (c.line.integral n)]

theorem trace_zero (c : VerticalLine M s D) (hF : p.chart.Observable p.L F) (x : M.G) :
    c.trace F x 0 = F (M.law.coord x) := by
  simpa only [AddCircle.coe_zero,c.line.zero,mul_one] using c.trace_real hF x 0

theorem trace_shift (c : VerticalLine M s D) (hF : p.chart.Observable p.L F)
    (x : M.G) (t : ℝ) (a : 𝕋) :
    c.trace F (x*c.line.z t) a = c.trace F x (a+(t:𝕋)) := by
  obtain ⟨y,rfl,_⟩ := circle_representative a
  rw [← AddCircle.coe_add,c.trace_real hF,c.trace_real hF,add_comm y,c.line.add,mul_assoc]

theorem Slope.trace_bound (h : c.Slope L) (hF : p.chart.Observable p.L F)
    (x : M.G) (a b : 𝕋) :
    ‖c.trace F x a - c.trace F x b‖ ≤ L * ‖a-b‖ := by
  obtain ⟨t,he,ht,hb⟩ := circle_representative (a-b)
  obtain ⟨u,hu,_⟩ := circle_representative b
  have he' : ((u+t:ℝ):𝕋) = a := by rw [coe_add,hu,he,add_sub_cancel]
  rw [← ht,← he',← hu,c.trace_real hF,c.trace_real hF,c.line.add,← mul_assoc]
  refine (hF.lip _ _).trans ?_
  rw [c.size.displacement,← c.line.central t,mul_inv_cancel_right]
  exact h t (hb.trans (by norm_num))

theorem Slope.continuous (h : c.Slope L) (hL : 0 ≤ L) (hF : p.chart.Observable p.L F)
    (x : M.G) : Continuous (c.trace F x) := by
  apply LipschitzWith.continuous (K := ⟨L,hL⟩)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm,dist_eq_norm]
  exact h.trace_bound hF x a b

theorem Slope.first (h : c.Slope L) (hL : 0 ≤ L) (hF : p.chart.Observable p.L F)
    (x : M.G) (a : 𝕋) :
    ‖c.trace F x 0 - c.trace F x a‖ ≤ L * ‖fourier 1 a - 1‖ := by
  have hh := h.trace_bound hF x 0 a
  rw [zero_sub,norm_neg] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (circle_norm_le a) hL)

end VerticalLine
end SarnakK.PrimeTransfer
