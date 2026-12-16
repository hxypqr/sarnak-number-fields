module

public import SarnakK.RealizeKDerivativeGraph

/-!
# Hereditary additive energy of large derivative spectra

Any partial graph consisting entirely of large Fourier coefficients of
the corresponding derivatives has large additive energy. The bound holds
for every restriction of such a graph, with no loss in the frequency
threshold.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]
  {f : G → ℂ} {H : Set G} {ψ : G → AddChar G ℂ} {τ : ℝ}

def density {I : Type} [Fintype I] (H : Set I) : ℝ :=
  𝔼 h, if h ∈ H then (1:ℝ) else 0

theorem density_nonneg {I : Type} [Fintype I] (H : Set I) : 0 ≤ density H :=
  Finset.expect_nonneg fun _ _ => by split <;> norm_num

theorem coefficient_bound (hf : ∀ x, ‖f x‖ ≤ 1) (χ : AddChar G ℂ) :
    ‖coefficient f χ‖ ≤ 1 := by
  refine (avg_norm _).trans (Finset.expect_le Finset.univ_nonempty fun x _ => ?_)
  rw [norm_mul,AddChar.norm_apply,mul_one]
  exact hf _

omit [Fintype G] in
theorem diff_bound (hf : ∀ x, ‖f x‖ ≤ 1) (h x : G) :
    ‖multiplicativeDiff f h x‖ ≤ 1 := by
  rw [multiplicativeDiff,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)

theorem spectrum_energy (hf : ∀ x, ‖f x‖ ≤ 1) (ht : 0 ≤ τ)
    (hH : ∀ h ∈ H, τ ≤ ‖coefficient (multiplicativeDiff f h) (ψ h)‖^2) :
    (density H * τ)^4 ≤ graphEnergy ψ H := by
  let c (h : G) := coefficient (multiplicativeDiff f h) (ψ h)
  let β (h : G) := if h ∈ H then conj (c h) else 0
  let w (h : G) := if h ∈ H then ‖c h‖^2 else (0:ℝ)
  have hb (h : G) : ‖β h‖ ≤ 1 := by
    by_cases hh : h ∈ H
    · rw [show β h = _ from ite_eq_left hh,Complex.norm_conj]
      exact coefficient_bound (diff_bound hf h) _
    simp [β,hh]
  have he (h : G) : (𝔼 x, multiplicativeDiff f h x * character ψ β h x) = (w h:ℂ) := by
    simp_rw [character,mul_left_comm (multiplicativeDiff f h _),← Finset.mul_expect]
    change β h * c h = _
    by_cases hh : h ∈ H
    · simp only [β,w,ite_eq_left hh,mul_comm (conj _),Complex.mul_conj',Complex.ofReal_pow]
    simp [β,w,hh]
  have hw : density H * τ ≤ 𝔼 h, w h := by
    rw [density,Finset.expect_mul]
    refine Finset.expect_le_expect fun h _ => ?_
    by_cases hh : h ∈ H
    · simpa only [w,ite_eq_left hh,one_mul] using hH h hh
    simp [hh,w]
  refine le_trans ?_ (graph_energy_bound ψ hf hb (fun h hh => ite_eq_right hh))
  apply pow_le_pow_left₀ (mul_nonneg (density_nonneg _) ht)
  simp only [he]
  have he' : (𝔼 h, (w h:ℂ)) = ((𝔼 h, w h:ℝ):ℂ) := by
    simp only [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_natCast]
  rw [he',Complex.norm_real,Real.norm_eq_abs]
  exact hw.trans (le_abs_self _)

end SarnakK.Hecke.CoordinateInverse.Derivative
