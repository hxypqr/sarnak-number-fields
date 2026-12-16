module

public import SarnakK.SeedPlan
public import SarnakK.SeedPenalty

/-!
# Deletion bound on an integral window

Any missing query points to a deficiency of weak divisors at its
translated site. The remaining divisors are charged their actual
squared fitting error. Both terms use the original divisor list.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Sampling
open NumberField Finset Seed
open scoped Classical BigOperators

variable {K I E : Type} [Field K] [NumberField K] [Fintype I] [Fintype E]
    {q : Ideal (𝓞 K)} {J : Finset K} {a : I → 𝓞 K} {v : E → 𝓞 K}
    (D : InitialBox J q a v)

omit [NumberField K] in
theorem InitialBox.drop_cost (z : 𝓞 K ⧸ q) (u : 𝓞 K → ↥J → 𝓞 K)
    (hu : ∀ d ∈ D.P, ∀ j : ↥J, (u d j : K) = (d : K) * j.val)
    (hv : ∀ i, ∀ d ∈ D.P, ∀ j : ↥J, ∃ k, v k = a i + u d j)
    (i : I) {d : 𝓞 K} (hd : d ∈ hitsAt D.P z (a i)) (j : ↥J)
    (hj : (a i : K) + (d : K)*j.val ∉ (D.plan z).eligible) :
    1 ≤ penalty q D.P id D.b u D.low d (z + Ideal.Quotient.mk q (a i)) := by
  obtain ⟨hd',hdiv⟩ := mem_filter.mp hd
  apply penalty_ge_one _ _ _ _ _ _ _ hdiv j
  by_contra! hn
  obtain ⟨k,hk⟩ := hv i d hd' j
  apply hj
  refine mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · rw [hk,map_add,← add_assoc]
    exact hn
  · rw [hk,← hu d hd' j]
    rfl

set_option maxHeartbeats 1000000 in
theorem InitialBox.loss_bound (ha : Function.Injective a) (z : 𝓞 K ⧸ q)
    (u : 𝓞 K → ↥J → 𝓞 K)
    (hu : ∀ d ∈ D.P, ∀ j : ↥J, (u d j : K) = (d : K) * j.val)
    (hv : ∀ i, ∀ d ∈ D.P, ∀ j : ↥J, ∃ k, v k = a i + u d j)
    (f : K → Bool) (F : K → ℝ) (hx : ∀ i, |F i| ≤ 1)
    (b : 𝓞 K → 𝓞 K → ℝ) (hb : ∀ i, ∀ d ∈ D.P, 0 ≤ b (a i) d)
    (hfit : ∀ i, ∀ d ∈ hitsAt D.P z (a i),
      (F (a i : K) - D.read (a i : K) (d : K) (fun j => f ((a i : K) + (d : K)*j.val)))^2 ≤
        b (a i) d) :
    (D.plan z).record.loss f F ≤ D.μ⁻¹ / Fintype.card I *
      ∑ i, ∑ d ∈ D.P, (b (a i) d +
        penalty q D.P id D.b u D.low d (z + Ideal.Quotient.mk q (a i))) := by
  let g (x d : K) := b (integralIndex x) (integralIndex d) +
    penalty q D.P id D.b u D.low (integralIndex d) (z + Ideal.Quotient.mk q (integralIndex x))
  let T := D.P.image (fun d : 𝓞 K => (d : K))
  have hd (i : K) (_ : i ∈ (D.plan z).window) : (D.plan z).divisors i ⊆ T :=
    image_mono _ (filter_subset _ _)
  refine ((D.plan z).bound_loss f F hx T hd g ?_ ?_ ?_).trans_eq ?_
  · intro x hx' d hd'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd'
    simp only [g,integralIndex_coe]
    exact add_nonneg (hb i p hp) (penalty_nonneg _ _ _ _ _ _ _)
  · intro x hx' d hd'
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hx').1
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp hd').1
    rw [integralIndex_coe] at hp
    simp only [g,integralIndex_coe]
    exact (hfit i p hp).trans (le_add_of_nonneg_right (penalty_nonneg _ _ _ _ _ _ _))
  · intro x hx' d hd' j hj hmiss
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hx').1
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd'
    rw [integralIndex_coe] at hp
    simp only [g,integralIndex_coe]
    exact (D.drop_cost z u hu hv i hp ⟨j,hj⟩ hmiss).trans
      (le_add_of_nonneg_left (hb i p (mem_filter.mp hp).1))
  · change D.μ⁻¹ / Fintype.card I * (∑ i ∈ castWindow a, ∑ d ∈ T, g i d) = _
    rw [castWindow,sum_image (cast_site_injective ha).injOn]
    simp_rw [T,sum_image (IsFractionRing.injective (𝓞 K) K).injOn,g,integralIndex_coe]

end SarnakK.Sampling
