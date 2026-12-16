module

public import SarnakK.UnitFibres
public import SarnakK.ResidueRays

/-!
# Compact support on prime generators

After undoing the dilation, the integral points in the support belong
to a bounded part of the integer lattice in the mixed space. This
counts the individual generators, including all their associates.
-/

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField SarnakK.Frequency

variable {K : Type} [Field K] [NumberField K]

theorem prime_finite_support (W : C(mixedEmbedding.mixedSpace K, ℂ)) (hW : HasCompactSupport W)
    {Q : ℝ} (hQ : 0 < Q) :
    Set.Finite {p : PrimeElement K | W (Q⁻¹ • arch K p.val) ≠ 0} := by
  let F : PrimeElement K → mixedEmbedding.mixedSpace K := fun p => arch K p.val
  have hi : Function.Injective F := by
    intro p q hpq
    exact Subtype.ext (IsFractionRing.injective (𝓞 K) K (mixedEmbedding_injective K hpq))
  have hc : IsCompact (tsupport W) := hW
  have hs := hc.image (show Continuous (fun x : mixedEmbedding.mixedSpace K => Q • x) from
    (continuous_const (y := Q)).smul (show Continuous (fun v : mixedEmbedding.mixedSpace K => v) from continuous_id))
  have hf := ZSpan.setFinite_inter (mixedEmbedding.latticeBasis K) (IsCompact.isBounded (α := mixedEmbedding.mixedSpace K) hs)
  refine (Set.Finite.preimage hi.injOn hf).subset ?_
  intro p hp
  refine ⟨⟨Q⁻¹ • arch K p.val,subset_tsupport W hp,smul_inv_smul₀ hQ.ne' _⟩,?_⟩
  exact (mixedEmbedding.mem_span_latticeBasis K).mpr ⟨p.val,rfl⟩

theorem prime_summable (W : C(mixedEmbedding.mixedSpace K, ℂ)) (hW : HasCompactSupport W)
    {Q : ℝ} (hQ : 0 < Q) (g : PrimeElement K → ℂ)
    (hg : ∀ p, W (Q⁻¹ • arch K p.val) = 0 → g p = 0) :
    Summable g := by
  apply summable_of_hasFiniteSupport
  exact (prime_finite_support W hW hQ).subset (fun p hp => mt (hg p) hp)

end SarnakK.Hecke
