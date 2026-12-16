module

public import SarnakK.PlaneKSandersSmooth

/-!
# A Croot–Sisask almost-period set of quasipolynomial density

For a set of density at least 2⁻ᵏ the sample size is 2²⁰ k³. The
double average of any function into [0,1] changes by at most 1/(128k)
under each of these translations, uniformly in the base point.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ} {r t : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {A T : Finset G}

def samples (k : ℕ) : ℕ := 2^20*k^3

theorem croot_sisask [Nonempty A] {f : G → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hk : 1 ≤ k)
    (hA : (Fintype.card G:ℝ) ≤ 2^k * A.card) :
    ∃ T : Finset G, (Fintype.card G:ℝ) ≤ 2^(k*samples k+1)*T.card ∧
      ∀ u ∈ T, ∀ x, |smooth A (smooth A f) (x+u) - smooth A (smooth A f) x| ≤
        1/(128*(k:ℝ)) := by
  let t := 1/(512*(k:ℝ))
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨T,hT,h⟩ := translate_error hf hA ht.le ht' (samples k)
  have hn : (samples k:ℝ) = 2^20*(k:ℝ)^3 := by norm_num [samples]
  have he : (samples k:ℝ)*t^2 = 4*k := by
    rw [hn]
    unfold t
    field_simp
    ring
  have he' : t*((samples k:ℝ)*(1/(128*(k:ℝ)))) = 16*k := by
    rw [hn]
    unfold t
    field_simp
    ring
  refine ⟨T,hT,fun u hu x => ?_⟩
  have h' := h u hu x
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h'
  apply le_of_mul_le_mul_left _ (by rw [hn]; positivity : 0 < (samples k:ℝ))
  apply le_of_mul_le_mul_left _ ht
  rw [he']
  linarith

end SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
