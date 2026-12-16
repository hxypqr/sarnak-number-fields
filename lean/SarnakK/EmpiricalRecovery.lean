module

public import SarnakK.SampledWindow
public import SarnakK.LimitSigns
public import SarnakK.LoweredDecay

/-!
# A reduction using the sampled residue and sign law

This version fixes the law before the tests and before the accuracy.
Only the exterior approximation and the prime row comparison are
required on that law. The reduction uses the full Jordan region in
the counting averages. It does not assume the region has positive volume.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology MeasureTheory PrimeClasses OrdinaryLaw PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

/-- An alternative sufficient condition for window realization.
The time coordinate has already been integrated over the fixed region.
This is an open hypothesis about the actual empirical limit. -/
def SampledRows (K : Type) [Field K] [NumberField K] (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ e : Coordinates K, LocalUniformity e →
    ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω →
    volume (frontier Ω) = 0 → ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
    ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
    ∀ ν : FiniteMeasure (CompactOrbit K),
      Samples e Ω R (U : Filter ℕ) (ν : Measure (CompactOrbit K)) →
      (∀ᵐ x ∂(ν : Measure (CompactOrbit K)), ∀ r : K, |readSign r x| = 1) →
    ∀ hs : ∀ i, MeasurePreserving (shiftState e i)
        (ν : Measure (CompactOrbit K)) (ν : Measure (CompactOrbit K)),
    ∃ ha : OriginApprox (ν : Measure (CompactOrbit K)),
    ∀ s : Finset (𝓞 K), s.Nonempty → Even s.card → ∀ ε : ℝ, 0 < ε →
      ∃ j ∈ s, ∃ B : RowFrame e s.card,
      LogPrimeAsymptotic B.T B.P ∧ KaiVolumeInput K
        (translateWindow (fun R => cube e (B.side R + 1)) B.offset) s.card ∧
      ∃ D : MixedRows (s := s) B W j, ∃ c : ℂ, ∀ n, ∀ g : (↥s → ℝ) → ℂ,
        Continuous g → (∀ a : ↥s → ℝ, (∀ i, |a i| ≤ 1) → ‖g a‖ ≤ 1) →
          ‖(sampledWindow e s (ν : Measure (CompactOrbit K)) hs ha).evaluate g -
            c * ExteriorWindow.push D n g‖ ≤ ε

set_option maxHeartbeats 1000000 in
theorem windows_of_sampled_rows {W : ℕ → Set (ℤ → ℂ)} (h : SampledRows K W) :
    WindowRealization K W := by
  intro e hl Ω hΩ hb s hs he R hR ε hε
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu := hR.mono_left hU
  obtain ⟨ν,hν,hstat,_⟩ := compact_limit e Ω hΩ hb R U hu
  have hsign := ae_all_abs_readSign_eq_one e Ω (ν : Measure (CompactOrbit K)) R hu hν
  obtain ⟨ha,ht⟩ := h e hl Ω hΩ hb R hR U hU ν hν hsign hstat
  obtain ⟨φ,hφ,hp⟩ := hν.approximate_original hU hstat ha s hε
  exact ⟨φ,hφ,sampledWindow e s (ν : Measure (CompactOrbit K)) hstat ha,hp,
    ht s hs he ε hε⟩

theorem both_of_lowered_and_sampled {W : ℕ → Set (ℤ → ℂ)}
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hs : Hecke.Hypothesis K → ∃ T : ℕ → Finset (𝓞 K), DyadicGain T ∧
      ∀ e : Coordinates K, LoweredDecay T e (pulledTests e W))
    (hw : SampledRows K W) : Theorem12 K ∧ Theorem11 K :=
  both_of_lowered_and_windows hi hs (windows_of_sampled_rows hw)

end SarnakK
