module

public import SarnakK.CharBridgePull
public import SarnakK.CharBridgePeel
public import SarnakK.HarmonicMarkTransfer

/-!
# Ordered prime marks preserve power cancellation

For each marked prime only the sixteenth root of its norm is lost.
The normalizing mass cancels against the remaining reciprocal norms.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Hecke
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {P : Finset (𝓞 K)} {F : 𝓞 K → ℂ}

private theorem ordered_scale {V u p B : ℝ} (hv : 0 < V) (hu : 0 < u)
    (hp : 0 < p) (hb : p ≤ B) :
    (V / (u*p))^(15/16:ℝ) ≤ (V/u)^(15/16:ℝ) * B^(1/16:ℝ) * (1/p) := by
  rw [show V / (u*p) = V/u/p by ring,Real.div_rpow (div_pos hv hu).le hp.le]
  have he : p ^ (15/16:ℝ) * p ^ (1/16:ℝ) = p := by
    rw [← Real.rpow_add hp]
    norm_num
  calc
    _ = (V/u)^(15/16:ℝ) * p^(1/16:ℝ) * (1/p) := by
      have hd : 0 < p ^ (15/16:ℝ) := by positivity
      field_simp
      linarith [he]
    _ ≤ _ := by gcongr

theorem ordered_bound (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hf : Function.HasFiniteSupport F) {M V B : ℝ} (hm : 0 ≤ M) (hv : 0 < V) (hb : 0 < B)
    (ht : ∀ p ∈ P, elemNorm p ≤ B)
    (h : ∀ a : 𝓞 K, a ≠ 0 → ‖∑' x, F (a*x)‖ ≤ M * (V / elemNorm a)^(15/16:ℝ))
    (j : ℕ) (a : 𝓞 K) (ha : a ≠ 0) :
    ‖∑' x, orderedMass P j x * F (a*x)‖ ≤
      M * (V / elemNorm a)^(15/16:ℝ) * (B^(1/16:ℝ))^j := by
  induction j generalizing a with
  | zero => simpa only [orderedMass,one_mul,pow_zero,mul_one] using h a ha
  | succ j ih =>
    have hn : ∀ p ∈ P, p ≠ 0 := fun _ h => (prime_sign (hp _ h)).1
    have hr := realMass_pos hne hp
    rw [(ordered_peel hn (finite_pull ha hf) j).tsum_eq,norm_div,← realMass_cast,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_iff₀ hr,realMass,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro p hP
    have hn' : ‖normN p‖ = elemNorm p := Complex.norm_natCast _
    simp only [← mul_assoc a,hn']
    have hpa := elemNorm_pos ha
    have hpp := elemNorm_pos (hn p hP)
    refine (ih (a*p) (mul_ne_zero ha (hn p hP))).trans ?_
    rw [elemNorm_mul,pow_succ]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ordered_scale hv hpa hpp (ht _ hP)) hm) (by positivity :
        0 ≤ (B ^ (1/16:ℝ)) ^ j)).trans_eq ?_
    ring

end SarnakK.PrimeTransfer
