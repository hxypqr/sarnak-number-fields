module

public import SarnakK.HeckeBridgeInterval
public import SarnakK.HeckeBridgeAffineTerms
public import SarnakK.HeckeBridgeModulus

/-!
# Simultaneous inverse families and clipped wave models

The interval input supplies no parameter net, regularity under affine
substitution, or estimate of the resulting entropy. The model conclusion
holds for every number field and every choice of integral coordinates,
with the same integer signal families.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Malcev
open NumberField PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (e : Coordinates K)

theorem Letter.codes (b : Letter) :
    ∃ k, CubeCodes e (integerPullbacks K b.signals) k := by
  obtain ⟨P,hP⟩ := trajectory_terms e b.data.degree
  apply b.data.chart.codes P b.data.nonneg b.obs
  rintro f ⟨w,⟨x,hx,rfl⟩,q,z,he⟩
  exact ⟨_,hP hx q z,funext he⟩

theorem signals_codes (T : Finset Letter) :
    ∃ k, CubeCodes e (integerPullbacks K (signals T)) k := by
  have he : integerPullbacks K (signals T) =
      ⋃ b ∈ T, integerPullbacks K b.signals := by
    ext f
    constructor
    · rintro ⟨w,hw,q,z,h⟩
      obtain ⟨b,hb,hb'⟩ := Set.mem_iUnion₂.mp hw
      exact Set.mem_iUnion₂.mpr ⟨b,hb,w,hb',q,z,h⟩
    intro h
    obtain ⟨b,hb,w,hw,q,z,he⟩ := Set.mem_iUnion₂.mp h
    exact ⟨w,Set.mem_iUnion₂.mpr ⟨b,hb,hw⟩,q,z,he⟩
  rw [he]
  exact CubeCodes.finite_union T _ fun b _ => b.codes e

theorem signals_model (T : Finset Letter) :
    CutModel e (sourceWaves K (signals T)) := by
  obtain ⟨k,hk⟩ := signals_codes e T
  exact sourceWaves_model hk

theorem CofinalInverse.models (h : CofinalInverse) :
    ∃ W : ℕ → Set (ℤ → ℂ), (∀ s : ℕ, 2 ≤ s → IntervalInverse W s) ∧
      ∀ (K : Type) [Field K] [NumberField K] (e : Coordinates K) (k : ℕ),
        CutModel e (sourceWaves K (W k)) := by
  obtain ⟨T,hT⟩ := h.interval
  exact ⟨fun k => signals (T k),hT,fun _ _ _ e k => signals_model e (T k)⟩

end SarnakK.Malcev
