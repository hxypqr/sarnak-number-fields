module

public import SarnakK.SeedMask
public import SarnakK.SeedWeight

/-!
# Agreement of the active rows with the periodic weight

The finite quotient controls the divisor test at all the translates
at once. The set of sites may be any injectively indexed integral box.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Sampling
open NumberField Finset Seed
open scoped Classical

variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {J V : Finset K} {T : Ideal (𝓞 K)}

omit [Fintype I] in
theorem cast_site_injective {a : I → 𝓞 K} (ha : Function.Injective a) :
    Function.Injective (fun i => (a i : K)) :=
  (IsFractionRing.injective (𝓞 K) K).comp ha

omit [NumberField K] in
def hitsAt (P : Finset (𝓞 K)) (z : 𝓞 K ⧸ T) (a : 𝓞 K) : Finset (𝓞 K) :=
  P.filter fun d => Ideal.Quotient.mk T d ∣ z + Ideal.Quotient.mk T a

theorem cast_hits_card (P : Finset (𝓞 K)) (z : 𝓞 K ⧸ T) (a : 𝓞 K) :
    (((hitsAt P z a).image (fun d : 𝓞 K => (d : K))).card : ℝ) =
      weakCount T P id (z + Ideal.Quotient.mk T a) := by
  rw [card_image_of_injective _ (IsFractionRing.injective (𝓞 K) K),weakCount_eq_card]
  rfl

theorem MaskPlan.matches (M : MaskPlan J V) (P : Finset (𝓞 K))
    (z : 𝓞 K ⧸ T) (a : I → 𝓞 K) (μ : ℝ)
    (hw : M.window = univ.image (fun i => (a i : K)))
    (hd : ∀ i, M.divisors (a i : K) = (hitsAt P z (a i)).image (fun d : 𝓞 K => (d : K)))
    (hc : M.c = μ⁻¹ / Fintype.card I) :
    M.record.matches (fun i => (a i : K))
      (fun i => firstWeight T P id μ M.lower M.upper (z + Ideal.Quotient.mk T (a i))) := by
  refine ⟨(filter_subset _ M.window).trans_eq hw,?_⟩
  intro i
  have hi : (a i : K) ∈ M.window := hw.symm ▸ mem_image_of_mem _ (mem_univ i)
  have hn : M.n (a i : K) = weakCount T P id (z + Ideal.Quotient.mk T (a i)) := by
    rw [MaskPlan.n,hd,cast_hits_card]
  change (if (a i : K) ∈ M.active then M.c * M.n (a i : K) else 0) = _
  simp only [firstWeight,MaskPlan.active,mem_filter,hi,true_and,hn,hc]
  split
  · exact div_mul_eq_mul_div _ _ _
  · exact (zero_div _).symm

end SarnakK.Sampling
