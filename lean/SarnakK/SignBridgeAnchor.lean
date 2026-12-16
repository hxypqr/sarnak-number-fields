module

public import SarnakK.SignBridgeFibre

/-!
# Complete slices inside translates of the step set

Each anchor places one whole fibre of the observation box inside
a translated sample set. Restricting a sum of squares to these
translates gives a lower bound with no boundary error.
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

variable {A C G : Type} [AddCommGroup A] [AddCommGroup C] [AddCommGroup G]
variable {B D : Finset A} {π : A →+ C} {ρ : A →+ G} {μ : Law G} {d : ℕ}

def Anchored (B : Finset A) (ρ : A →+ G) (π : A →+ C) (μ : Law G) (d : ℕ) : Prop :=
  Function.Injective μ.atIndex ∧ ∃ z : Fin d × C → G, Function.Injective z ∧
    ∀ a, ∀ x ∈ B, (∃ i, z a + μ.atIndex i = ρ x) ↔ π x = a.2

theorem Anchored.mono (h : Anchored B ρ π μ d) (hs : D ⊆ B) : Anchored D ρ π μ d := by
  obtain ⟨hm,z,hz,ha⟩ := h
  exact ⟨hm,z,hz,fun a x hx => ha a x (hs hx)⟩

theorem anchor_sum (hB : PreservesDiff B ρ) (hm : Function.Injective μ.atIndex)
    (z : G) (r : C) (ha : ∀ x ∈ B, (∃ i, z + μ.atIndex i = ρ x) ↔ π x = r)
    (f : A → ℂ) :
    (∑ i, extendZero B ρ f (z + μ.atIndex i)) = ∑ x ∈ fibre B π r, f x := by
  let S := Finset.univ.image fun i => z + μ.atIndex i
  have hs : Set.InjOn (fun i => z + μ.atIndex i) (Finset.univ : Finset μ.Index) :=
    fun _ _ _ _ he => hm (add_left_cancel he)
  have ht : (fibre B π r).image ρ ⊆ S := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,hi⟩ := (ha x hx).mpr h
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  have hi : Set.InjOn ρ (fibre B π r : Set A) :=
    hB.injOn.mono (fun _ hx => (Finset.mem_filter.mp hx).1)
  calc
    _ = ∑ y ∈ S, extendZero B ρ f y := (Finset.sum_image hs).symm
    _ = ∑ y ∈ (fibre B π r).image ρ, extendZero B ρ f y := by
      symm
      refine Finset.sum_subset ht (fun y hy hn => ?_)
      by_contra he
      obtain ⟨x,hx,rfl⟩ := extendZero_support he
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hy
      exact hn (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨hx,(ha x hx).mp ⟨i,hi⟩⟩))
    _ = _ := by
      rw [Finset.sum_image hi]
      exact Finset.sum_congr rfl fun x hx => extendZero_apply hB f (Finset.mem_filter.mp hx).1

variable [Fintype G] [Fintype C]

def stepWeight (μ : Law G) (d : ℕ) : ℝ := d / (Fintype.card μ.Index : ℝ)^2

theorem Anchored.lower (h : Anchored B ρ π μ d) (hB : PreservesDiff B ρ) (f : A → ℂ) :
    stepWeight μ d * restrictedCubeSum B [π.ker] f / Fintype.card G ≤
      mixed [μ] (extendZero B ρ f) := by
  obtain ⟨hm,z,hz,ha⟩ := h
  rw [mixed_energy,uniform_avg,Fintype.expect_eq_sum_div_card]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let F (x : G) := ‖μ.avg fun y => extendZero B ρ f (x+y)‖^2
  have he (a : Fin d × C) :
      F (z a) = ‖∑ x ∈ fibre B π a.2, f x‖^2 / (Fintype.card μ.Index : ℝ)^2 := by
    dsimp only [F,Law.avg]
    rw [Fintype.expect_eq_sum_div_card,anchor_sum hB hm (z a) _ (ha a),norm_div,
      Complex.norm_natCast,div_pow]
  calc
    _ = ∑ a, F (z a) := by
      simp only [he,Fintype.sum_prod_type,← Finset.sum_div,restricted_energy,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,stepWeight]
      ring
    _ = ∑ x ∈ Finset.univ.image z, F x := (Finset.sum_image hz.injOn).symm
    _ ≤ ∑ x, F x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)

end SarnakK.DifferenceLaw
