module

public import SarnakK.SignBridgeLiftProjected

/-!
# Seed counts and row bounds inside the projected graph
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype P] {S I : Finset V} {G H : Graph ↥I P}
    {M N : ℝ}

def put (hs : S ⊆ I) (x : ↥S) : ↥I := ⟨x.val,hs x.property⟩

omit [Fintype P] in
theorem put_inj (hs : S ⊆ I) : Function.Injective (put hs) :=
  fun _ _ he => Subtype.ext (congrArg (fun i : ↥I => i.val) he)

omit [Fintype P] in
theorem fan_eq (h : OnVertices G S) (hs : S ⊆ I) (x : ↥S) :
    outgoing G projected S x.val = fan G (put hs x) := by
  unfold outgoing
  rw [h.induced_eq]
  ext e
  unfold fan
  rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _),
    @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
  exact and_congr_right fun _ => ⟨fun hx => Subtype.ext hx,fun hx =>
    congrArg (fun i : ↥I => i.val) hx⟩

theorem Simple.rows (h : Simple G) (hg : OnVertices G S) (hs : S ⊆ I) (hM : 0 < M)
    (hn : 0 < (Fintype.card P:ℝ)) (x : ↥S) :
    1/M * ∑ y, labelKernel G projected S M (Fintype.card P) x y ≤ 1 := by
  rw [labelKernel_row _ _ _ hM,fan_eq hg hs,div_le_iff₀ (by positivity),one_mul]
  have h₁ : (fan G (put hs x)).card ≤ Fintype.card P^2 := by
    rw [sq,← Fintype.card_prod,← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun e => (e.1.2,e.2.2))
      (fun _ _ => Finset.mem_univ _) ?_
    intro e he f hf heq
    obtain ⟨he,he'⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp he
    obtain ⟨hf,hf'⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hf
    exact h.edge_eq he hf (he'.trans hf'.symm) (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
  exact_mod_cast h₁

variable {σ t₀ t β : ℝ} {U V' : Finset ↥S} {Z : ℕ → Finset ↥S}

theorem starting_fans (hg : OnVertices G S) (hs : S ⊆ I) (hM : 0 < M)
    (hn : 0 < (Fintype.card P:ℝ)) (ht : 0 < t₀)
    (hr : LiftRegion (1/M) σ t₀ t β (labelKernel G projected S M (Fintype.card P)) U V' Z) :
    t₀/2*M ≤ (U.image (put hs)).card ∧
      ∀ x ∈ U.image (put hs), t₀/2*(Fintype.card P:ℝ)^2 ≤ (fan G x).card := by
  constructor
  · rw [Finset.card_image_iff.mpr (put_inj hs).injOn]
    have h := hr.leftSize
    rw [mass,one_div,inv_mul_eq_div,le_div_iff₀ hM] at h
    exact (mul_le_mul_of_nonneg_right (half_le_self ht.le) hM.le).trans h
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  have h := (half_le_self ht.le).trans ((hr.left y hy).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => labelKernel_nonneg G projected S hM _ _ _))
      (by positivity)))
  rw [labelKernel_row _ _ _ hM,fan_eq hg hs,le_div_iff₀ (by positivity)] at h
  exact h

end SarnakK.SimLift
