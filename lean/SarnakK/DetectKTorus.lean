module

public import SarnakK.DetectKGraph
public import SarnakK.RaisingBridgeFourier

/-!
# Fourier projection in a single coordinate of a periodic function
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Periodic
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

local notation "𝕋" => AddCircle (1:ℝ)
local notation "μ" => @haarAddCircle 1 inferInstance

variable {I : Type} [Fintype I] {M : ℕ} {f : (I → ℝ) → ℂ}

structure Good (M : ℕ) (f : (I → ℝ) → ℂ) : Prop where
  lattice : ∀ i x (n : ℤ), f (x + Pi.single i n) = f x
  lip : ∀ x y, ‖f x - f y‖ ≤ M * ‖x-y‖

def Axis (i : I) (k : ℤ) (f : (I → ℝ) → ℂ) :=
  ∀ x (t : ℝ), f (x + Pi.single i t) = fourier k (t:𝕋) * f x

def trace (i : I) (f : (I → ℝ) → ℂ) (x : I → ℝ) (z : 𝕋) :=
  f (x + Pi.single i (equivIco 1 0 z).val)

def project (i : I) (k : ℤ) (f : (I → ℝ) → ℂ) (x : I → ℝ) :=
  fourierCoeff (trace i f x) k

omit [Fintype I] in
theorem single_sum (i : I) (a b : ℝ) :
    (Pi.single i (a+b) : I → ℝ) = Pi.single i a + Pi.single i b := by
  funext j
  simp only [Pi.single_apply,Pi.add_apply]
  split <;> simp

theorem single_norm (i : I) (a : ℝ) : ‖(Pi.single i a : I → ℝ)‖ ≤ |a| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro j
  rw [Pi.single_apply]
  split <;> simp

namespace Good

variable (h : Good M f) (i : I) (x : I → ℝ)
include h

theorem trace_real (t : ℝ) : trace i f x (t:𝕋) = f (x + Pi.single i t) := by
  let u := (equivIco 1 0 (t:𝕋)).val
  have he : ((u-t:ℝ):𝕋) = 0 := by
    rw [coe_sub,show (u:𝕋) = (t:𝕋) from coe_equivIco,sub_self]
  obtain ⟨n,hn⟩ := (coe_eq_zero_iff _).mp he
  rw [zsmul_eq_mul,mul_one] at hn
  have hu : u = t+n := by linarith only [hn]
  change f (x + Pi.single i u) = _
  rw [hu,single_sum,← add_assoc,h.lattice]

theorem trace_zero : trace i f x 0 = f x := by
  simpa using h.trace_real i x 0

theorem trace_shift (t : ℝ) (a : 𝕋) :
    trace i f (x + Pi.single i t) a = trace i f x (a+(t:𝕋)) := by
  obtain ⟨y,rfl,_⟩ := circle_representative a
  rw [← AddCircle.coe_add,h.trace_real,h.trace_real,add_comm y,single_sum,add_assoc]

theorem trace_estimate (a b : 𝕋) :
    ‖trace i f x a - trace i f x b‖ ≤ M * ‖a-b‖ := by
  obtain ⟨t,he,ht,_⟩ := circle_representative (a-b)
  obtain ⟨u,hu,_⟩ := circle_representative b
  have he' : ((u+t:ℝ):𝕋) = a := by rw [coe_add,hu,he,add_sub_cancel]
  rw [← ht,← he',← hu,h.trace_real,h.trace_real,single_sum,← add_assoc]
  refine (h.lip _ _).trans ?_
  rw [add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (single_norm i t) (Nat.cast_nonneg _)

theorem continuous : Continuous (trace i f x) := by
  apply LipschitzWith.continuous (K := ⟨M,Nat.cast_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm,dist_eq_norm]
  exact h.trace_estimate i x a b

theorem trace_bound (z : 𝕋) :
    ‖trace i f x 0 - trace i f x z‖ ≤ (M:ℝ) * ‖fourier 1 z - 1‖ := by
  have hh := h.trace_estimate i x 0 z
  rw [zero_sub,norm_neg] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (circle_norm_le z) (Nat.cast_nonneg _))

theorem character (k : ℤ) : Axis i k (project i k f) := by
  intro y t
  rw [project,project,← complex_shift]
  exact congrArg (fun g : 𝕋 → ℂ => fourierCoeff g k) (funext (h.trace_shift i y t))

end Good
end SarnakK.PrimeTransfer.MarkWave.Periodic
