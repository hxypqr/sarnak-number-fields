module

public import SarnakK.AnalyticKGlobal
public import SarnakK.AnalyticKSource

/-!
# The Dedekind normalization with a polynomial vertical bound

Source coordinates are relative to `LeanPool/Odlyzko/CompletedZeta` in
LeanPool/lean-pool at commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.

* `Defs.lean` 23–33 divides Deligne's complex Gamma factor by two.
* `FunctionalEquation.lean` 292, 319–331, 351–354, 398–402 gives the
  pole-cleared entire function and its symmetry and right-hand values.
* `VerticalGrowth.lean` 209, 229–244 gives the polynomial vertical estimate,
  here used only for the strip from -3/2 to 4.

The cited results in that revision are for totally complex fields. The
transport below works for every signature whenever the same four properties
are available. No hypothesis on the signature is silently discharged here.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField InfinitePlace Set
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def dedekindVerticalSeries (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (Module.finrank ℚ K : ℂ) * s * (1-s) *
    (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s/2) *
      (Gammaℝ s ^ nrRealPlaces K * (Gammaℂ s / 2) ^ nrComplexPlaces K) * dedekindZeta K s)

def DedekindVertical (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ s : ℂ, F s = F (1-s)) ∧
    (∀ s : ℂ, 1 < s.re → F s = dedekindVerticalSeries K s) ∧
    ∃ A : ℝ, 0 ≤ A ∧ ∀ σ t : ℝ, σ ∈ Icc (-3/2) 4 →
      ‖F (σ + t * I)‖ ≤ A * (1 + |t|)^2

def dedekindVerticalScalar (K : Type) [Field K] [NumberField K] : ℂ :=
  -(2 : ℂ)^nrComplexPlaces K / (Module.finrank ℚ K : ℂ)

theorem dedekindVertical_eq (K : Type) [Field K] [NumberField K]
    (s : ℂ) (hs : 1 < s.re) :
    dedekindVerticalScalar K * dedekindVerticalSeries K s = normalizedDedekind K s := by
  have hd : (Module.finrank ℚ K : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  have he : ((|(discr K : ℝ)| : ℝ) : ℂ) = ((discr K).natAbs : ℂ) := by
    rw [← ofReal_natCast,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [normalizedDedekind_eq K s hs,dedekindVerticalScalar,dedekindVerticalSeries,he,div_pow]
  field_simp
  ring

theorem DedekindVertical.equation (h : DedekindVertical K) : DedekindEquation K := by
  obtain ⟨F,hd,hr,hs,A,hA,h⟩ := h
  let c := dedekindVerticalScalar K
  let Ξ := fun s : ℂ => c * F s
  have he (s : ℂ) (hz : 1 < s.re) : Ξ s = normalizedDedekind K s := by
    unfold Ξ c
    rw [hs s hz,dedekindVertical_eq K s hz]
  have hf (s : ℂ) : Ξ (1-s) = Ξ s := congrArg (c * ·) (hr s).symm
  have hg : QuadraticStrip Ξ := by
    refine ⟨‖c‖*A,1,by positivity,zero_le_one,fun s hz => ?_⟩
    have hb := h s.re s.im ⟨hz.1.le,hz.2.le⟩
    rw [re_add_im] at hb
    unfold Ξ
    rw [norm_mul,mul_assoc,one_mul]
    refine mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left ?_ hA)) (norm_nonneg _)
    linarith [Real.add_one_le_exp ((1+|s.im|)^2)]
  refine ⟨Ξ,hd.const_mul c,normalizedDedekind_order he hf hg,hf,fun s hz => ?_⟩
  exact (he s hz).trans (normalizedDedekind_eq K s hz)

theorem NonNormCompletedEquation.with_vertical (h : NonNormCompletedEquation K)
    (hz : DedekindVertical K) : CompletedHecke K := h.with_zeta hz.equation

end SarnakK.Hecke
