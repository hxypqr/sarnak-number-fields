module

public import SarnakK.SignBridgeArithmetic
public import SarnakK.TraceEndpoint

/-!
# A finite arithmetic input for weighted signs

First take a large prime scale P, then a large sampling radius X.
The dimension, the list and the shape parameter B are fixed before
either limit. Each centre in the finite sum may use a different wave.
The bound involves neither the chosen ordinary law nor a dictionary.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory OrdinaryLaw PrimeTransfer PrimeClasses
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}
local notation "Test" => (𝓞 K → ℂ)
local notation "dK" => Module.finrank ℚ K
local notation "Y" => TimedOrbit K

def BoundedWaves (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ c, ∀ w ∈ W c, ∀ i, ‖w i‖ ≤ 1

theorem BoundedWaves.compact (h : BoundedWaves W) (e : Coordinates K) (c : ℕ) :
    IsCompact (closure (pulledTests e W c)) := by
  apply bounded_list_compact
  intro φ hφ i
  rcases hφ with rfl | ⟨H,w,hw,rfl⟩
  · simp
  · exact h c w hw _

def CentreBound (e : Coordinates K) (A : BallSupply K) (S : Set Test) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
    ∀ φ : 𝓞 K → Test, (∀ n, φ n ∈ S) →
      (∑ n ∈ region e (Metric.closedBall 0 (B * P)) X,
        markedSignSum e (A.T P) P n (φ n)) ≤
          (ε * ((2 * B)^dK * (P : ℝ)^dK)) * X^dK

def FiniteWeightedSigns (K : Type) [Field K] [NumberField K]
    (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ e : Coordinates K, LocalUniformity e →
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
      ∀ A : BallSupply K, Metric.ball (1 : mixedEmbedding.mixedSpace K) A.r ⊆ G →
        ∀ c B, 0 < B → CentreBound e A (pulledTests e W c) B

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}

theorem CentreBound.limit {S : Set Test} (L : UpperBox e Ω R U A)
    (hs : S.Nonempty) (hc : IsCompact (closure S))
    (hR : Tendsto R (U : Filter ℕ) atTop) (h : CentreBound e A S L.B) :
    Tendsto (fun p : ℕ => ∫ y : TimedOrbit K, traceMaximum e (A.T p) p S hc y
      ∂unitMass (L.law p : Measure (TimedOrbit K))) atTop (𝓝 (0 : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε),eventually_gt_atTop 0] with p hp hp'
  have hT (q : 𝓞 K) (hq : q ∈ A.T p) := (prime_sign (A.bounds p q hq).1).1
  have hb := (L.samples p).maximal_sign_bound (A.T p) p hR hT S hs hc hp
  have hpos : 0 < (2 * L.B)^dK * (p : ℝ)^dK := by
    have := L.pos
    positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg
    (traceMaximum_nonneg e (A.T p) p S hc hs)),unitMass_integral,L.mass hR hp']
  exact lt_of_le_of_lt ((inv_mul_le_iff₀ hpos).mpr
    (hb.trans_eq (mul_comm _ _))) (half_lt_self hε)

def finiteSignEnvelope (hw : BoundedWaves W) (L : UpperBox e Ω R U A)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (h : ∀ c, CentreBound e A (pulledTests e W c) L.B) : SignEnvelope L W where
  H c p := traceMaximum e (A.T p) p (pulledTests e W c) (hw.compact e c)
  nonneg c p := traceMaximum_nonneg e (A.T p) p _ (hw.compact e c) ⟨0,Or.inl rfl⟩
  finite c p _ := by
    letI := timed_borel K
    exact BoundedContinuousFunction.integrable _ (traceMaximum e (A.T p) p _ (hw.compact e c))
  dominates c p _ := Eventually.of_forall fun y _ hφ =>
    traceMaximum_dominates e (A.T p) p _ (hw.compact e c) y hφ
  small c := (h c).limit L ⟨0,Or.inl rfl⟩ (hw.compact e c) hR

theorem FiniteWeightedSigns.weighted (h : FiniteWeightedSigns K W) (hw : BoundedWaves W) :
    WeightedSigns K W := by
  intro e hl Ω _ _ R hR U hu
  obtain ⟨G,hG,hg⟩ := h e hl
  refine ⟨G,hG,?_⟩
  intro A hA L
  exact ⟨finiteSignEnvelope hw L (hR.mono_left hu) (fun c => hg A hA c L.B L.pos)⟩

theorem both_of_finite_signs (hw : BoundedWaves W)
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (hl : Hypothesis K → ∀ e : Coordinates K, ∃ A : BallSupply K,
      DyadicLevels A.T e (pulledTests e W))
    (hf : Hypothesis K → TraceRecovery K)
    (ht : Hypothesis K → FiniteWeightedSigns K W) : Theorem12 K ∧ Theorem11 K :=
  both_of_trace_estimates hi hm hv hl hf (fun h => (ht h).weighted hw)

end SarnakK.Hecke
