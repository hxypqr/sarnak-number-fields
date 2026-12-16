module

public import SarnakK.LawEntropyMixed
public import SarnakK.LawEntropyTwo

/-!
# A common suffix for the two row tests

The normalized first-stage errors are known after averaging over
prefixes. In the terminal errors the average also includes the suffix.
Moving the explicit prices through these sums permits a single suffix
to be selected independently of the prefix.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical BigOperators Topology

theorem mixedCost_affine (η d δ u a : ℝ) :
    mixedCost η d δ u a = 2048 * u + 2448 * η * a + mixedCost η d δ 0 0 := by
  unfold mixedCost RecordFit.wordCost
  ring

theorem mixedCost_average {I : Type} [Fintype I] (p u a : I → ℝ) (hm : ∑ i, p i = 1)
    {η d δ U E : ℝ} (hη : 0 ≤ η) (hu : ∑ i, p i * u i ≤ U) (ha : ∑ i, p i * a i ≤ E) :
    ∑ i, p i * mixedCost η d δ (u i) (a i) ≤ mixedCost η d δ U E := by
  have he (i) : p i * mixedCost η d δ (u i) (a i) =
      2048 * (p i * u i) + 2448 * η * (p i * a i) + p i * mixedCost η d δ 0 0 := by
    rw [mixedCost_affine]
    ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hm,one_mul]
  rw [mixedCost_affine η d δ U E]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num))
    (mul_le_mul_of_nonneg_left ha (by positivity))) le_rfl

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A B : EntropyHistory e R U}

theorem EntropySuffix.choose_mixed (D : EntropySuffix A B)
    {C : Type} [Fintype C] (σ : C ≃ D.Index) (π : C → ℝ) (hπ : ∀ j, D.prob (σ j) = π j)
    (u : A.Index → D.Index → ℝ) (a : A.Index → ℝ) (cost : A.Index → C → ℝ)
    {η d δ t b : ℝ} (hη : 0 ≤ η)
    (hu : ∑ i, A.prob i * (∑ j, D.prob j * u i j) ≤ t)
    (ha : ∑ i, A.prob i * a i ≤ b)
    (hc : ∀ i, ∑ j, π j * cost i j ≤ mixedCost η d δ (∑ j, π j * u i (σ j)) (a i)) :
    ∃ j, ∑ i, A.prob i * cost i j ≤ mixedCost η d δ t b := by
  have he (f : D.Index → ℝ) : (∑ j, D.prob j * f j) = ∑ j, π j * f (σ j) :=
    (Fintype.sum_equiv σ _ _ fun j => by rw [hπ]).symm
  suffices h : ∑ i, A.prob i * (∑ j, D.prob j * cost i (σ.symm j)) ≤ mixedCost η d δ t b by
    obtain ⟨j,hj⟩ := D.select (fun i j => cost i (σ.symm j)) h
    exact ⟨σ.symm j,hj⟩
  refine le_trans ?_ (mixedCost_average A.prob _ a A.mass hη hu ha)
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (A.nonneg i)
  rw [he (fun j => cost i (σ.symm j)),he (u i)]
  simpa only [Equiv.symm_apply_apply] using hc i

theorem mixedCost_limit {ι : Type} {l : Filter ι} {u a d δ : ι → ℝ} (η : ℝ)
    (hu : Tendsto u l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (hd : Tendsto d l (𝓝 0)) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i => mixedCost η (d i) (δ i) (u i) (a i)) l (𝓝 0) := by
  unfold mixedCost RecordFit.wordCost
  have h₁ := (ha.add (hd.sqrt.const_mul 4)).const_mul η
  have h₂ := ha.add (hδ.sqrt.const_mul 4)
  simpa using ((((h₁.add hu).const_mul 2048).add ((h₂.const_mul η).const_mul 256)).add
    (h₁.const_mul 128)).add (((h₂.const_mul 2).const_mul η).const_mul 8)

end SarnakK.OrdinaryLaw
