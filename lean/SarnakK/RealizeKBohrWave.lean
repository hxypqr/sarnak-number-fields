module

public import SarnakK.RealizeKBohrCutoff

/-!
# Translating a cutoff local character

The phase is a local homomorphism on the whole cutoff support and
its small translates. Consequently its autocorrelation is a unit
phase times a nonnegative weighted overlap.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {S : Finset (AddChar G ℂ)}
  {x h : G} {ρ : ℝ} {φ : G → AddChar G ℂ} (w : G)

def localWave (w : G) (S : Finset (AddChar G ℂ)) (φ : G → AddChar G ℂ) (x : G) :=
  (cutoff S x:ℂ) * skew φ x w

theorem localWave_bound (S : Finset (AddChar G ℂ)) (φ : G → AddChar G ℂ) (x : G) :
    ‖localWave w S φ x‖ ≤ 1 := by
  rw [localWave,norm_mul,skew_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (cutoff_nonneg _ _)]
  exact cutoff_le _ _

theorem localWave_translate (hφ : LocallyAdditive φ (bohr S (1/4)))
    (hh : h ∈ bohr S (1/8)) (x : G) :
    localWave w S φ (x+h) = cutoff S (x+h) * skew φ x w * skew φ h w := by
  by_cases hf : cutoff S (x+h) = 0
  · simp [hf,localWave]
  have hx := cutoff_support hf
  have ht : x ∈ bohr S (1/4) := by
    simpa using (bohr_mono (show (1:ℝ)/8 + 1/8 ≤ 1/4 by norm_num) (bohr_sub hx hh))
  have hle : (1:ℝ)/8 ≤ 1/4 := by norm_num
  rw [localWave,hφ.skew_add ht (bohr_mono hle hh) (bohr_mono hle hx),mul_assoc]

theorem localWave_change (hφ : LocallyAdditive φ (bohr S (1/4))) (hr : 0 ≤ ρ)
    (hr' : ρ ≤ 1/8) (hh : h ∈ bohr S ρ) (x : G) :
    ‖localWave w S φ (x+h) - localWave w S φ x * skew φ h w‖ ≤ 8*ρ := by
  rw [localWave_translate w hφ (bohr_mono hr' hh),localWave,← sub_mul,← sub_mul,
    ← Complex.ofReal_sub,norm_mul,norm_mul,skew_norm,skew_norm,mul_one,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  exact cutoff_change hr hh x

theorem localWave_diff (hφ : LocallyAdditive φ (bohr S (1/4))) (hh : h ∈ bohr S (1/8))
    (x : G) : multiplicativeDiff (localWave w S φ) h x =
      ((cutoff S (x+h)*cutoff S x:ℝ):ℂ) * skew φ h w := by
  have hz : skew φ x w * conj (skew φ x w) = 1 := by
    rw [Complex.mul_conj',skew_norm]
    norm_num
  rw [multiplicativeDiff,localWave_translate w hφ hh,localWave,map_mul,
    Complex.conj_ofReal,Complex.ofReal_mul]
  conv_rhs => rw [← mul_one (_ * skew φ h w),← hz]
  ring

theorem localWave_autocorrelation (hφ : LocallyAdditive φ (bohr S (1/4)))
    (hh : h ∈ bohr S (1/8)) :
    ‖autocorrelation (localWave w S φ) h‖ = 𝔼 x, cutoff S (x+h)*cutoff S x := by
  have he : (𝔼 x, ((cutoff S (x+h)*cutoff S x:ℝ):ℂ)) =
      ((𝔼 x, cutoff S (x+h)*cutoff S x:ℝ):ℂ) := by
    simp only [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_natCast]
  simp only [autocorrelation,localWave_diff w hφ hh,← Finset.expect_mul]
  rw [he,norm_mul,skew_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (Finset.expect_nonneg fun _ _ => mul_nonneg
    (cutoff_nonneg _ _) (cutoff_nonneg _ _))

end SarnakK.Hecke.CoordinateInverse.Derivative
