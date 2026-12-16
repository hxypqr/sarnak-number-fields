module

public import SarnakK.OrdinaryRows

/-!
# Specializations used by the all-orders argument

The logarithmic prime sum is the form appropriate to Mitsui's theorem.
It is required only on the chosen family, never for arbitrary subsets
of a window. The positive limiting constant absorbs the volume and the
fixed change of basis. Linear forms estimates are also local to the
specific family in the witness.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology MeasureTheory PrimeClasses
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

def LogPrimeAsymptotic (T : ℕ → Finset (𝓞 K)) (P : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun n =>
    (∑ y ∈ T n, Real.log (Ideal.absNorm (Ideal.span ({y} : Set (𝓞 K))) : ℝ)) /
      (P n : ℝ) ^ Module.finrank ℚ K) atTop (𝓝 c)

theorem LogPrimeAsymptotic.lower {T : ℕ → Finset (𝓞 K)} {P : ℕ → ℕ}
    (h : LogPrimeAsymptotic T P) (hPinf : Tendsto P atTop atTop)
    {L : ℝ} (hL : 0 < L) (hup : ∀ᶠ n in atTop, ∀ y ∈ T n,
      (Ideal.absNorm (Ideal.span ({y} : Set (𝓞 K))) : ℝ) ≤ L * (P n : ℝ) ^ Module.finrank ℚ K) :
    MitsuiLower T P atTop := by
  let d := Module.finrank ℚ K
  obtain ⟨c,hc,hsum⟩ := h
  let A := (d : ℝ) + 1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨(c / 2) / A, by positivity, ?_⟩
  have ht : Tendsto (fun n => (P n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hPinf
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_ge_atTop L), hup, (tendsto_order.mp hsum).1 _ (half_lt_self hc)]
    with n hP hL' hn hlim
  have hp := zero_lt_one.trans hP
  have hb (y : 𝓞 K) (hy : y ∈ T n) :
      Real.log (Ideal.absNorm (Ideal.span ({y} : Set (𝓞 K))) : ℝ) ≤
        A * Real.log (P n : ℝ) := by
    let v := (Ideal.absNorm (Ideal.span ({y} : Set (𝓞 K))) : ℝ)
    by_cases hv : 0 < v
    · have hh : v ≤ L * (P n : ℝ) ^ d := hn y hy
      refine (Real.log_le_log hv hh).trans ?_
      rw [Real.log_mul hL.ne' (pow_pos hp _).ne', Real.log_pow]
      unfold A
      linarith only [Real.log_le_log hL hL']
    · have hz : v = 0 := le_antisymm (not_lt.mp hv) (Nat.cast_nonneg _)
      change Real.log v ≤ _
      rw [hz, Real.log_zero]
      exact mul_nonneg hA.le (Real.log_pos hP).le
  have hmass : c / 2 * (P n : ℝ) ^ d ≤
      (T n).card * (A * Real.log (P n : ℝ)) := by
    refine ((lt_div_iff₀ (pow_pos hp _)).mp hlim).le.trans ?_
    exact (Finset.sum_le_sum hb).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  rw [div_le_iff₀ (Real.log_pos hP), div_mul_eq_mul_div, div_le_iff₀ hA]
  exact hmass.trans_eq (by ring)

theorem OrdinaryRows.count {e : Coordinates K} {W : ℕ → Set (ℤ → ℂ)} {k : ℕ}
    (D : OrdinaryRows e k W) (h : LogPrimeAsymptotic D.T D.P) :
    MitsuiLower D.T D.P atTop := by
  obtain ⟨L,hL,hup⟩ := D.upperNorm
  exact h.lower D.large hL (hup.mono fun n hn y hy => hn ⟨y,hy⟩)

/-- Give the data along the sequence actually extracted from the law.
The interval theorem has the same family of tests in the short-box and
recovery steps. Realizing these data is an open internal obligation. -/
def OrdinaryRowRealization (K : Type) [Field K] [NumberField K]
    (W : ℕ → Set (ℤ → ℂ)) (hi : ∀ s : ℕ, 2 ≤ s → IntervalInverse W s) : Prop :=
  ∀ e : Coordinates K, LocalUniformity e →
    ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω →
    volume (frontier Ω) = 0 → ∀ s : Finset (𝓞 K), s.Nonempty → Even s.card →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop → ∀ ε : ℝ, 0 < ε →
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ j ∈ s, ∃ D : OrdinaryRows e s.card W,
      ∃ hsum : LogPrimeAsymptotic D.T D.P, KaiVolumeInput K D.window s.card ∧
        let M := D.toRecord (D.count hsum) (hi (D.m+2) (by omega))
        ∃ V : M.Values (𝓞 K),
          (∀ᶠ n in atTop, ∀ z i x t, |V n z i x t| ≤ 1) ∧
          Tendsto (M.gap s (fun i => i - j) V) atTop (𝓝 0) ∧
          ∃ c : ℂ, ∀ᶠ n in atTop,
            ‖(evenAverage e Ω s (R (φ n)) : ℂ) - c * M.exterior s V n‖ ≤ ε

theorem records_of_rows {W : ℕ → Set (ℤ → ℂ)}
    {hi : ∀ s : ℕ, 2 ≤ s → IntervalInverse W s}
    (h : OrdinaryRowRealization K W hi) : RecordRealization K := by
  intro e hloc Ω hΩ hb s hs he R hR ε hε
  obtain ⟨φ,hφ,j,hj,D,hsum,hvol,hdata⟩ := h e hloc Ω hΩ hb s hs he R hR ε hε
  have hdet := hi (D.m+2) (by omega)
  exact ⟨φ,hφ,j,hj,D.toRecord (D.count hsum) hdet,
    D.forms_of_volume (D.count hsum) hdet hvol,hdata⟩

theorem both_of_interval_and_rows {W : ℕ → Set (ℤ → ℂ)}
    (hi : ∀ s : ℕ, 2 ≤ s → IntervalInverse W s)
    (hmax : Hecke.Hypothesis K → ∀ e : Coordinates K, MaximalTestDecay e (pulledTests e W))
    (hr : OrdinaryRowRealization K W hi) : Theorem12 K ∧ Theorem11 K :=
  both_of_interval_and_records hi hmax (records_of_rows hr)

end SarnakK
