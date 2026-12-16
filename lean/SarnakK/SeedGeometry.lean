module

public import SarnakK.SeedSize
public import SarnakK.IdealRows

/-!
# Uniform initial dictionary estimates from the diameter of the enlarged box

Apply ideal packing to both lists of sites. There is one constant for
all levels, divisors, fine moduli and all auxiliary decoder choices.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Sampling
open NumberField Finset Seed Filter
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

theorem initial_packing (e : Coordinates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
    ∀ {I E : Type} [Fintype I] [Fintype E]
      {q : Ideal (𝓞 K)} {J : Finset K} {a : I → 𝓞 K} {v : E → 𝓞 K}
      (D : InitialBox J q a v),
      Function.Injective a → Function.Injective v →
      (∀ x y j, |(e (a x - a y) j : ℝ)| ≤ R) →
      (∀ x y j, |(e (v x - v y) j : ℝ)| ≤ R) →
      (∑ d ∈ D.P, invNorm d = D.μ) →
      (∀ d ∈ D.P, q ≤ Ideal.span {d}) →
      ∀ {u : 𝓞 K}, u ≠ 0 → (∀ d ∈ D.P, D.b d * u = d) →
      ∀ {B : ℝ}, (∀ d ∈ D.P, (Ideal.absNorm (Ideal.span {d}) : ℝ) ≤ B) →
      ∀ z : 𝓞 K ⧸ q,
        (∑ i ∈ (D.plan z).record.active, (D.plan z).record.ρ i) ≤
          (B + C * R ^ Module.finrank ℚ K) / Fintype.card I ∧
        ((D.plan z).record.eligible.card : ℝ) ≤
          (B + C * R ^ Module.finrank ℚ K * (Ideal.absNorm (Ideal.span {u}) : ℝ)) *
            D.μ / D.low := by
  obtain ⟨C,hC,h⟩ := ideal_rows e
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with R hR
  intro I E _ _ q J a v D ha hv hd hD hμ hr u hu hm B hB z
  have hr' (d) (hd : d ∈ D.P) : q ≤ Ideal.span {D.b d} := by
    apply le_trans (hr d hd)
    rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨u,(hm _ hd).symm⟩
  exact ⟨D.weight_cap ha hμ hr hB (hR a ha hd) z,
    D.sample_size hμ hu hm hr' hB (hR v hv hD) z⟩

end SarnakK.Sampling
