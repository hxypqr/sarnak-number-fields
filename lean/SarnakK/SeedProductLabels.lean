module

public import SarnakK.SeedProducts

/-!
# Recovering labels from the actual multiplier

The prime tests distinguish all pairs, irrespective of the unit
corrections. The weak divisor is recovered by removing exactly the
fixed denominator, while the label of the output remains unchanged.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open NumberField Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    (D : ProductData K) (η : ProductIndex K → (𝓞 K)ˣ)

theorem ProductData.value_inj {κ : ProductIndex K → (𝓞 K)ˣ}
    {u v : ProductIndex K} (hu : u ∈ D.pairs) (hv : v ∈ D.pairs)
    (h : D.value η u = D.value κ v) : u = v := by
  have h₁ : u.1 = v.1 := by rw [← D.small η hu,h,D.small κ hv]
  have h₂ : ({u.2} : Finset (𝓞 K)) = {v.2} := by rw [← D.large η hu,h,D.large κ hv]
  exact Sigma.ext h₁ (heq_of_eq (singleton_inj.mp h₂))

theorem ProductData.injOn : Set.InjOn (D.value η) ↑D.pairs :=
  fun _ hu _ hv h => D.value_inj η hu hv h

def ProductData.pick (x : 𝓞 K) : ProductIndex K :=
  if h : ∃ u ∈ D.pairs, D.value η u = x then h.choose else ⟨∅,0⟩

theorem ProductData.pick_eq (x : 𝓞 K) (hx : x ∈ D.family η) :
    D.pick η x ∈ D.pairs ∧ D.value η (D.pick η x) = x := by
  have h := mem_image.mp hx
  rw [ProductData.pick,dite_eq_left h]
  exact h.choose_spec

theorem ProductData.family_ne (x : 𝓞 K) (hx : x ∈ D.family η) : x ≠ 0 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact mul_ne_zero (η u).ne_zero (D.raw_ne hu)

def ProductData.weak (x : 𝓞 K) : 𝓞 K :=
  let u := D.pick η x
  (η u : 𝓞 K) * ((∏ i ∈ u.1, i) * u.2)

theorem ProductData.weak_eq (x : 𝓞 K) (hx : x ∈ D.family η) :
    D.weak η x * D.a = x := by
  refine Eq.trans ?_ (D.pick_eq η x hx).2
  unfold ProductData.weak ProductData.value ProductData.raw
  ring

theorem ProductData.small_eq (x : 𝓞 K) (hx : x ∈ D.family η) :
    (D.S.filter fun i => x ∈ Ideal.span {i}) = (D.pick η x).1 := by
  obtain ⟨hu,he⟩ := D.pick_eq η x hx
  exact (congrArg (fun y => D.S.filter fun i => y ∈ Ideal.span {i}) he.symm).trans (D.small η hu)

def ProductData.labels
    (p q : 𝓞 K → Ideal (𝓞 K))
    (hp : ∀ i ∈ D.S, p i = Ideal.span {i}) (hq : ∀ i ∈ D.L, q i = Ideal.span {i}) :
    LabelData D.S p D.L q (D.family η) id D.m :=
  let hS : ∀ x ∈ D.family η, (D.S.filter fun i => x ∈ p i) = (D.pick η x).1 :=
    fun x hx => (filter_congr (fun i hi => by rw [hp i hi])).trans (D.small_eq η x hx)
  { large := fun x => (D.pick η x).2
    small_size := by
      intro x hx
      rw [id_eq,hS x hx]
      exact (D.pair (D.pick_eq η x hx).1).2.1
    large_eq := by
      intro x hx
      obtain ⟨hu,he⟩ := D.pick_eq η x hx
      rw [id_eq]
      refine (filter_congr (fun i hi => ?_)).trans (D.large η hu)
      rw [hq i hi,he]
    unique := by
      intro x hx y hy h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      change (D.S.filter fun i => x ∈ p i) = (D.S.filter fun i => y ∈ p i) at h₁
      rw [hS x hx,hS y hy] at h₁
      have he : D.pick η x = D.pick η y := Sigma.ext h₁ (heq_of_eq h₂)
      exact (D.pick_eq η x hx).2.symm.trans ((congrArg (D.value η) he).trans (D.pick_eq η y hy).2) }

end SarnakK.Seed
