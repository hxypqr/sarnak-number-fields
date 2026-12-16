module

public import SarnakK.TimedStationarity
public import SarnakK.OrbitQuotient

/-!
# Ideal residue marginals of a timed law

Translation invariance makes every ideal residue uniform, with the total
mass of the window retained. The sampling hypothesis also forces the
two readings for nested ideals to agree under projection. Consequently
products of residue observables can be evaluated on a common quotient.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Y" => TimedOrbit K

/-- The time coordinate need not have compact support. The residue test
is bounded because it factors through the compact state coordinate. -/
theorem timed_residue_integral (e : Coordinates K) (μ : Measure Y) [IsFiniteMeasure μ]
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) [Fintype (𝓞 K ⧸ I)] (g : (𝓞 K ⧸ I) → ℝ) :
    (∫ x, g (readIdeal e I hI x.2) ∂μ) = μ.real Set.univ * (𝔼 z, g z) := by
  letI := timed_borel K
  let F (z : 𝓞 K ⧸ I) (x : Y) := g (readIdeal e I hI x.2 + z)
  have hg : Continuous (fun x : Y => g (readIdeal e I hI x.2)) :=
    (continuous_readIdeal e I hI g).comp continuous_snd
  have hi (z : 𝓞 K ⧸ I) : Integrable (F z) μ := by
    let f : CompactOrbit K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun y => g (readIdeal e I hI y + z), continuous_readIdeal e I hI (fun u => g (u+z))⟩
    let G : Y →ᵇ ℝ := f.compContinuous ⟨Prod.snd, continuous_snd⟩
    exact BoundedContinuousFunction.integrable μ G
  have he (z : 𝓞 K ⧸ I) : (∫ x, F z x ∂μ) = ∫ x, g (readIdeal e I hI x.2) ∂μ := by
    obtain ⟨i, rfl⟩ := Ideal.Quotient.mk_surjective z
    calc
      _ = ∫ x, g (readIdeal e I hI (timedShift e i x).2) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact congrArg g (readIdeal_shiftState e I hI i x.2).symm
      _ = ∫ x, g (readIdeal e I hI x.2) ∂(μ.map (timedShift e i)) :=
        (integral_map (hs i).measurable.aemeasurable hg.measurable.aestronglyMeasurable).symm
      _ = _ := by rw [(hs i).map_eq]
  have hmean (x : Y) : (𝔼 z : 𝓞 K ⧸ I, F z x) = 𝔼 z, g z :=
    Fintype.expect_equiv (Equiv.addLeft (readIdeal e I hI x.2)) _ _ (fun _ => rfl)
  calc
    _ = 𝔼 z : 𝓞 K ⧸ I, (∫ x, F z x ∂μ) := by simp_rw [he, Fintype.expect_const]
    _ = ∫ x, (𝔼 z : 𝓞 K ⧸ I, F z x) ∂μ := by
      simp only [Fintype.expect_eq_sum_div_card]
      rw [integral_div, integral_finsetSum _ (f := F) (fun z _ => hi z)]
    _ = _ := by
      simp_rw [hmean]
      rw [integral_const, smul_eq_mul]

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ}
    {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

/-- The two ideal coordinates are read at different rational moduli.
Their consistency holds on the sampled law, even without stationarity. -/
theorem TimedSamples.readIdeal_factor (h : TimedSamples e Ω R l μ)
    {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hIJ : I ≤ J) :
    ∀ᵐ x ∂μ, Ideal.Quotient.factor hIJ (readIdeal e I hI x.2) = readIdeal e J hJ x.2 := by
  letI := timed_borel K
  let m := idealModulus I hI
  let n := idealModulus J hJ
  let A := Fin dK → ZMod (m : ℕ)
  let B := Fin dK → ZMod (n : ℕ)
  let d (z : A × B) : ℝ :=
    if Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I (residueLift e m z.1)) =
        Ideal.Quotient.mk J (residueLift e n z.2) then 0 else 1
  have hd : Continuous d := continuous_of_discreteTopology
  have hm : Continuous (fun x : CompactOrbit K => x.2 m) :=
    (continuous_apply m).comp continuous_snd
  have hn : Continuous (fun x : CompactOrbit K => x.2 n) :=
    (continuous_apply n).comp continuous_snd
  let f : CompactOrbit K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => d (x.2 m, x.2 n), hd.comp (hm.prodMk hn)⟩
  let g : Y →ᵇ ℝ := f.compContinuous ⟨Prod.snd,continuous_snd⟩
  have hg (x : Y) : g x = if Ideal.Quotient.factor hIJ (readIdeal e I hI x.2) =
      readIdeal e J hJ x.2 then 0 else 1 := rfl
  have hzero (r : ℝ) (u : 𝓞 K) : g (timedState e r u) = 0 := by
    rw [hg]
    change (if Ideal.Quotient.factor hIJ (readIdeal e I hI (state e u)) =
      readIdeal e J hJ (state e u) then (0 : ℝ) else 1) = 0
    rw [readIdeal_state, readIdeal_state, Ideal.Quotient.factor_mk, ite_eq_left rfl]
  have ht := h g
  simp only [hzero, Finset.sum_const_zero, zero_div] at ht
  have hz : (∫ x, g x ∂μ) = 0 := tendsto_nhds_unique ht tendsto_const_nhds
  have hpos : (0 : Y → ℝ) ≤ ⇑g := by
    intro x
    change 0 ≤ g x
    rw [hg]
    split <;> norm_num
  have hae : ∀ᵐ x ∂μ, g x = 0 :=
    (integral_eq_zero_iff_of_nonneg hpos (BoundedContinuousFunction.integrable μ g)).mp hz
  filter_upwards [hae] with x hx
  by_contra hne
  rw [hg, ite_eq_right hne] at hx
  exact one_ne_zero hx

/-- Evaluate any pair of residue tests on one finer ideal quotient.
For the joint law of two primes one may take their product as I. -/
theorem TimedSamples.residue_pair_integral (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    {I J L : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hL : L ≠ ⊥)
    (hIJ : I ≤ J) (hIL : I ≤ L) [Fintype (𝓞 K ⧸ I)]
    (g : (𝓞 K ⧸ J) → (𝓞 K ⧸ L) → ℝ) :
    (∫ x, g (readIdeal e J hJ x.2) (readIdeal e L hL x.2) ∂μ) =
      μ.real Set.univ * (𝔼 z : 𝓞 K ⧸ I,
        g (Ideal.Quotient.factor hIJ z) (Ideal.Quotient.factor hIL z)) := by
  refine Eq.trans ?_ (timed_residue_integral e μ hs I hI
    (fun z => g (Ideal.Quotient.factor hIJ z) (Ideal.Quotient.factor hIL z)))
  apply integral_congr_ae
  filter_upwards [h.readIdeal_factor hI hJ hIJ, h.readIdeal_factor hI hL hIL] with x hx hy
  rw [hx, hy]

end SarnakK.OrdinaryLaw
