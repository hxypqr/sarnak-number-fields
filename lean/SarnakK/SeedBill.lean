module

public import SarnakK.SeedRecord

/-!
# The actual initial dictionary loss on the normalized law

The mean over sites and the mass of the sampled region cancel exactly.
There are two terms. The fit is evaluated only on the common lower
window. The query failures are evaluated entirely in the finite ring.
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
local notation "Y" => TimedOrbit K

variable (A : SeedFamily K) [Fintype (𝓞 K ⧸ A.q)] (W : EntropyWindow e R U)

def SeedFamily.deleted (b : 𝓞 K → 𝓞 K) (u : 𝓞 K → ↥J → 𝓞 K) : ℝ :=
  A.mass⁻¹ * ∑ d ∈ A.P, 𝔼 z, penalty A.q A.P id b u A.low d z

theorem SeedFamily.deletion_integral (hR : Tendsto R (U : Filter ℕ) atTop)
    (b : 𝓞 K → 𝓞 K) (u : 𝓞 K → ↥J → 𝓞 K) :
    (∑ d : ↥A.P, ∫ y, A.deletion e b u d y ∂W.law) =
      W.law.real Set.univ * ∑ d ∈ A.P, 𝔼 z, penalty A.q A.P id b u A.low d z := by
  rw [← sum_attach A.P,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  exact timed_residue_integral e W.law (W.sampled.stationary W.bounded W.boundary hR)
    A.q A.ne (penalty A.q A.P id b u A.low d.val)

set_option maxHeartbeats 2500000 in
theorem SeedFamily.integrated (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    (hs : ∀ d : ↥A.P, (timeMul e d.val) ⁻¹' W.region ⊆ Ψ)
    (v : E → 𝓞 K) (b : 𝓞 K → 𝓞 K) (u : 𝓞 K → ↥J → 𝓞 K)
    (hu : ∀ d ∈ A.P, ∀ j : ↥J, (u d j : K) = (d : K)*j.val)
    (hv : ∀ i, ∀ d ∈ A.P, ∀ j : ↥J, ∃ k, v k = W.site i + u d j)
    {g : SeedCode K n × (↥J → ℝ) → ℝ} (hm : Measurable g) (hg : ∀ z, |g z| ≤ 1) :
    (∫ y, (A.record e W.site v b hg (seedPayload e A.ne A.nz n y)).loss
      (seedBit y) (fun i => prediction W.law i y) ∂unitMass W.law) ≤
      ((A.P.card : ℝ) / (W.law.real Set.univ * A.mass)) *
        (∫ z, (fitWord (seedFunction g) z - prediction ν 0 z)^2 ∂ν) + A.deleted b u := by
  let _ : MeasurableSpace (𝓞 K ⧸ A.q) := ⊤
  let _ : MeasurableSingletonClass (𝓞 K ⧸ A.q) := ⟨fun _ => trivial⟩
  have ht := seedPayload_measurable e A.ne A.nz n
  have hi (p : ↥A.P) : Integrable (A.deletion e b u p) W.law :=
    periodic_integrable e A.ne (penalty A.q A.P id b u A.low p.val)
  have hc : 0 ≤ A.mass⁻¹ / Fintype.card W.V :=
    div_nonneg (inv_nonneg.mpr A.pos.le) (Nat.cast_nonneg _)
  have he := W.sampled.seed_cost W.bounded W.boundary hR hν hΨ
    (univ.image W.site) A.P A.nz hs (seedFunction_measurable hm) (fun z => hg _)
    (A.record e W.site v b hg) (seedPayload e A.ne A.nz n) ht
    (A.deletion e b u) hi hc (A.loss W.sampled W.bounded W.boundary hR
      W.site W.injective v b u hu hv hg)
  refine he.trans_eq ?_
  rw [card_image_of_injective _ W.injective,card_univ,A.deletion_integral W hR]
  unfold SeedFamily.deleted
  have hn : (Fintype.card W.V : ℝ) ≠ 0 := by positivity
  have hp := W.positive.ne'
  have hA := A.pos.ne'
  field_simp

end SarnakK.OrdinaryLaw
