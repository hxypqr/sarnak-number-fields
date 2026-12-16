module

public import SarnakK.SeedBill
public import SarnakK.SeedGeometry

/-!
# A seed word on an actual timed window

All costs are numeric and all row sizes are controlled by ideal packing.
The lower approximation, chosen before the set of divisors, is the only
predictor supplied to the construction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory Sampling Seed Finset
open scoped NumberField Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [Fintype E]
    {e : Coordinates K} {Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {ν : Measure (TimedOrbit K)} [IsFiniteMeasure ν]
    {n : ℕ} {J : Finset K}

def SeedFamily.messageBound (A : SeedFamily K) (n B : ℕ) : ℕ :=
  Ideal.absNorm A.q * (2^n * ((B * (n+1)) ^ Module.finrank ℚ K) ^ n) ^ A.P.card

variable (A : SeedFamily K) [Fintype (𝓞 K ⧸ A.q)] (W : EntropyWindow e R U)

theorem SeedFamily.cost_bound (v : E → 𝓞 K) (n m : ℕ) {B : ℕ}
    (hB : ∀ d ∈ A.P, Ideal.absNorm (Ideal.span {d}) ≤ B) :
    Real.log (2 * (Fintype.card (SeedPayload A.q A.nz n) : ℝ)) +
      m * Real.log (((castWindow v).card : ℝ) * 2 + 1) ≤
    Real.log (2 * (A.messageBound n B : ℝ)) +
      m * Real.log ((Fintype.card E : ℝ) * 2 + 1) := by
  apply add_le_add
  · apply Real.log_le_log (by positivity)
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (seedPayload_bound A.nz n hB)) (by norm_num)
  · have hv : (castWindow v).card ≤ Fintype.card E :=
      card_image_le.trans_eq card_univ
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.log_le_log (by positivity)
    gcongr

def rowPacking {I : Type} [Fintype I] (a : I → 𝓞 K) (L : ℝ) : Prop :=
  ∀ M : Ideal (𝓞 K), M ≠ ⊥ → ∀ w : 𝓞 K ⧸ M,
    ((univ.filter fun i => w = Ideal.Quotient.mk M (a i)).card : ℝ) ≤
      1 + L / (Ideal.absNorm M : ℝ)

set_option maxHeartbeats 3000000 in
theorem SeedFamily.output (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    (hs : ∀ d : ↥A.P, (timeMul e d.val) ⁻¹' W.region ⊆ Ψ)
    (v : E → 𝓞 K) (b : 𝓞 K → 𝓞 K) (u : 𝓞 K → ↥J → 𝓞 K)
    (hu : ∀ d ∈ A.P, ∀ j : ↥J, (u d j : K) = (d : K)*j.val)
    (hv : ∀ i, ∀ d ∈ A.P, ∀ j : ↥J, ∃ k, v k = W.site i + u d j)
    {a₀ : 𝓞 K} (ha : a₀ ≠ 0) (hfactor : ∀ d ∈ A.P, b d * a₀ = d)
    {g : SeedCode K n × (↥J → ℝ) → ℝ} (hm : Measurable g) (hg : ∀ z, |g z| ≤ 1)
    (hJ : ∀ j ∈ J, j ≠ 0)
    {B : ℕ} (hB : ∀ d ∈ A.P, Ideal.absNorm (Ideal.span {d}) ≤ B)
    {L θ S V c : ℝ} (h₁ : rowPacking W.site L) (h₂ : rowPacking v L)
    (hθ : 0 < θ) (hone : θ ≤ 1) (hS : 0 < S) (hV : 0 < V)
    (hsize : ((B : ℝ) + L * (Ideal.absNorm (Ideal.span {a₀}) : ℝ)) *
      A.mass / A.low * θ ≤ S)
    (hvar : ((B : ℝ) + L) / Fintype.card W.V * ((J.card : ℝ)^2 /
      (A.low * θ^J.card)) ≤ V)
    {m : ℕ} (hcap : 2 * S ≤ m)
    (hc : Real.log (2 * (A.messageBound n B : ℝ)) +
      m * Real.log ((Fintype.card E : ℝ) * 2 + 1) ≤ c) :
    ∃ w : EntropyWord (A.state W c), w.error ≤
      2 * (((A.P.card : ℝ) / (W.law.real Set.univ * A.mass)) *
        (∫ z, (fitWord (seedFunction g) z - prediction ν 0 z)^2 ∂ν) + A.deleted b u) + 4 * V := by
  let _ : MeasurableSpace (𝓞 K ⧸ A.q) := ⊤
  let _ : MeasurableSingletonClass (𝓞 K ⧸ A.q) := ⟨fun _ => trivial⟩
  have hr (d) (hd : d ∈ A.P) : A.q ≤ Ideal.span {b d} := by
    apply le_trans (A.resolves d hd)
    rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨a₀,(hfactor _ hd).symm⟩
  have hB' (d) (hd : d ∈ A.P) : (Ideal.absNorm (Ideal.span {d}) : ℝ) ≤ B :=
    Nat.cast_le.mpr (hB _ hd)
  refine A.word W c (A.record e W.site v b hg) hJ hθ hone hS hV ?_ ?_ ?_
    hcap ((A.cost_bound v n m hB).trans hc) (seedPayload e A.ne A.nz n)
    (seedPayload_measurable _ _ _ _) ?_ (A.integrated W hR hν hΨ hs v b u hu hv hm hg)
  · intro t i hi
    exact ((A.box e W.site v b hg t).plan t.1).lower_bound i hi
  · intro t
    exact (mul_le_mul_of_nonneg_right ((A.box e W.site v b hg t).sample_size
      A.mass_eq ha hfactor hr hB' h₂ t.1) hθ.le).trans hsize
  · intro t
    have hp := A.low_pos
    exact (mul_le_mul_of_nonneg_right ((A.box e W.site v b hg t).weight_cap
      W.injective A.mass_eq A.resolves hB' h₁ t.1)
      (show 0 ≤ (J.card : ℝ)^2 / (A.low * θ^J.card) by positivity)).trans hvar
  · exact Eventually.of_forall fun y =>
      (A.box e W.site v b hg (seedPayload e A.ne A.nz n y)).matches (readIdeal e A.q A.ne y.2)

end SarnakK.OrdinaryLaw
