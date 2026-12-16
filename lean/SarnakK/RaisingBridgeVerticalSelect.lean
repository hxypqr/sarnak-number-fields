module

public import SarnakK.RaisingBridgeVerticalComponent
public import SarnakK.RaisingBridgeFreezeCost

/-!
# Selecting a single central frequency over all cut windows

Fejér averaging is applied to the complex correlation separately in
each window. Summing the norm inequalities before choosing the frequency
avoids any assumption on the mass of an individual window.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open OrdinaryLaw Vertical

local notation "𝕋" => AddCircle (1:ℝ)
namespace VerticalLine
variable {p : Presentation} {M : Realization p} {s D N : ℕ}
    {ι : Type} [Fintype ι] {I : ι → Set (𝓞 K)} {e : Coordinates K}
    {x : ι → 𝓞 K} {L X H β c : ℝ} {k : ℕ} {f : 𝓞 K → ℂ}
    {ψ : ι → 𝓞 K → ℂ} {F : ι → Space p.dim → ℂ} {u : VerticalLine M s D}


set_option maxHeartbeats 600000 in
theorem Slope.select {A ε : ℝ} (h : u.Slope A) (hA : 0 ≤ A)
    (hF : ∀ j, p.chart.Observable p.L (F j)) (g : ι → 𝓞 K → Space p.dim)
    (hψ : ∀ j n, ‖ψ j n‖ ≤ 1) (f : 𝓞 K → ℂ) (I : ι → Set (𝓞 K)) (L X : ℝ)
    (hε : 0 < ε) (hN : 0 < N) (hn : (A/ε)^2 ≤ (N:ℝ)) :
    ∃ l : ℤ, l.natAbs < N ∧ windowTotal I L X f ψ (fun j => F j ∘ g j) ≤
      N * windowTotal I L X f ψ (fun j => u.component l (F j) ∘ g j) +
      (∑ j, ∑ n ∈ annulus K (2*L) X with n ∈ I j, ‖f n‖) * (2*ε) := by
  let T (j : ι) := (annulus K (2*L) X).filter (fun n => n ∈ I j)
  let y (j : ι) (n : 𝓞 K) := M.law.coord.symm (g j n)
  let a (j : ι) (n : 𝓞 K) (z : 𝕋) := u.trace (F j) (y j n) z
  let b (j : ι) (z : 𝕋) := ∑ n ∈ T j, f n * ψ j n * a j n z
  let w (j : ι) := ∑ n ∈ T j, ‖f n‖
  have ha (j n) : Continuous (a j n) := h.continuous hA (hF j) _
  have hb (j) : Continuous (b j) :=
    continuous_finsetSum _ (fun n _ => continuous_const.mul (ha j n))
  have hw (j) : 0 ≤ w j := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hl (j z) : ‖b j 0-b j z‖ ≤ w j * (A*‖fourier 1 z-1‖) := by
    unfold b w
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [← mul_sub,norm_mul,norm_mul]
    exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (hψ j n))
      (h.first hA (hF j) (y j n) z) (norm_nonneg _) (norm_nonneg _)
  obtain ⟨l,hl',hh⟩ := common_frequency b w hb hw hl hε hN hn
  have hzero (j) : b j 0 = ∑ n ∈ T j, f n * ψ j n * F j (g j n) := by
    unfold b a y
    simp only [u.trace_zero (hF j),Equiv.apply_symm_apply]
  have he (j) : fourierCoeff (b j) l = ∑ n ∈ T j,
      f n * ψ j n * u.component l (F j) (g j n) :=
    complex_sum (T j) (fun n => f n * ψ j n) (a j) (ha j) l
  simp only [hzero,he] at hh
  exact ⟨l,hl',hh⟩

def width (s : ℕ) := (lipPower s + 3)*2

def price (s : ℕ) := 2 + width s

theorem payment {T U W : ℝ} (hD : 2 ≤ D) (ht : 0 ≤ T)
    (hm : 2*W ≤ (D:ℝ)*T) (hu : 0 ≤ U)
    (h : T/D ≤ (↑(D^width s):ℝ)*U + W*(2*((D:ℝ)^3)⁻¹)) :
    T/(↑(D^price s):ℝ) ≤ U := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast hD
  have hp : (0:ℝ) < D := by linarith
  have he : W*(2*((D:ℝ)^3)⁻¹) ≤ T/(2*D) := by
    rw [← mul_assoc,mul_comm W,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ D*T*(2*D) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ T*D^2 by positivity)]
  have hb : T/(2*D) ≤ (↑(D^width s):ℝ)*U := by
    rw [show T/D = T/(2*D)+T/(2*D) by ring] at h
    linarith only [h,he]
  rw [div_le_iff₀ (by positivity)] at hb
  rw [div_le_iff₀ (by positivity),price,Nat.cast_pow,pow_add]
  rw [Nat.cast_pow] at hb
  exact hb.trans ((by ring : (D:ℝ)^width s*U*(2*D) = U*((2*D)*(D:ℝ)^width s)).trans_le
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) hu))

theorem select (u : VerticalLine M s D) (h : KernelGrowth.Good M s D)
    (hc : (PowerPath.integer_modulus s).choose ≤ D) (hx : 0 ≤ X)
    (hF : ∀ j, p.chart.Observable p.L (F j)) (g : ι → 𝓞 K → Space p.dim)
    (hψ : ∀ j n, ‖ψ j n‖ ≤ 1)
    (hm : 2 * (∑ j, ∑ n ∈ annulus K (2*L) X with n ∈ I j, ‖f n‖) ≤ (D:ℝ)*X^dK)
    (ht : X^dK/D ≤ windowTotal I L X f ψ (fun j => F j ∘ g j)) :
    ∃ l : ℤ, l.natAbs < D^width s ∧
      (∀ j, p.chart.Observable p.L (u.component l (F j))) ∧
      X^dK/(↑(D^price s):ℝ) ≤ windowTotal I L X f ψ (fun j => u.component l (F j) ∘ g j) := by
  have hd : 0 < D := le_trans (by decide) h.two
  have he : ((D:ℝ)^lipPower s / ((D:ℝ)^3)⁻¹)^2 ≤ (↑(D^width s):ℝ) := by
    rw [width,Nat.cast_pow,pow_mul,pow_add,div_inv_eq_mul]
  have hs := u.slope_bound h hc
  obtain ⟨l,hl,hh⟩ := hs.select (by positivity) hF g hψ f I L X
    (by positivity : (0:ℝ) < ((D:ℝ)^3)⁻¹) (pow_pos hd _) he
  refine ⟨l,hl,fun j => hs.component (by positivity) l (hF j),?_⟩
  exact payment h.two (by positivity) hm (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (ht.trans hh)

end VerticalLine
end SarnakK.PrimeTransfer
