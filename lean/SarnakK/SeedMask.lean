module

public import SarnakK.SeedMajorant

/-!
# A record built from the original divisors and eligible points

The surviving list is the filter by simultaneous eligibility of every
query. The pre-deletion list fixes both the denominator and the weight.
The decoder receives exactly the sampled signs at the specified sites.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Sampling
open Finset
open scoped Classical BigOperators

variable {K : Type} [DecidableEq K] [Field K] {J V : Finset K}

structure MaskPlan (J V : Finset K) where
  window : Finset K
  eligible : Finset K
  inside : eligible ⊆ V
  divisors : K → Finset K
  nz : ∀ i, ∀ d ∈ divisors i, d ≠ 0
  lower : ℝ
  upper : ℝ
  positive : 0 < lower
  c : ℝ
  nonneg : 0 ≤ c
  read : K → K → (↥J → Bool) → ℝ
  bound : ∀ i d b, |read i d b| ≤ 1

variable (P : MaskPlan J V)

def MaskPlan.n (i : K) : ℝ := (P.divisors i).card

def MaskPlan.active : Finset K :=
  P.window.filter fun i => P.lower ≤ P.n i ∧ P.n i ≤ P.upper

def MaskPlan.kept (i : K) : Finset K :=
  (P.divisors i).filter fun d => sites J i d ⊆ P.eligible

def MaskPlan.record : Record J V where
  active := P.active
  eligible := P.eligible
  sub := P.inside
  D := P.kept
  w := P.n
  ρ := fun i => P.c * P.n i
  a := fun i d f => P.read i d (fun j => f (i + d * j.val))
  queries := fun _ _ _ h => (mem_filter.mp h).2
  ne := fun i _ d h => P.nz i d (mem_filter.mp h).1
  bound := fun i _ d _ _ => P.bound i d _
  depends := by
    intro i _ d _ f g h
    exact congrArg (P.read i d) (funext fun j => h _ (mem_image_of_mem _ j.property))
  denom := by
    intro i _
    exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  pos := fun i _ => mul_nonneg P.nonneg (Nat.cast_nonneg _)

theorem MaskPlan.lower_bound (i : K) (hi : i ∈ P.record.active) : P.lower ≤ P.record.w i :=
  (mem_filter.mp hi).2.1

theorem MaskPlan.sum_bound :
    (∑ i ∈ P.record.active, P.record.ρ i) ≤ P.c * ∑ i ∈ P.window, P.n i := by
  rw [mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mul_nonneg P.nonneg (Nat.cast_nonneg _))

theorem MaskPlan.nonempty (i : K) (hi : i ∈ P.record.active) : (P.divisors i).Nonempty :=
  card_pos.mp (Nat.cast_pos.mp (P.positive.trans_le (P.lower_bound i hi)))

theorem MaskPlan.dropped {i d : K} (hd : d ∈ P.divisors i) (hn : d ∉ P.record.D i) :
    ∃ j ∈ J, i + d*j ∉ P.eligible := by
  by_contra! h
  apply hn
  exact mem_filter.mpr ⟨hd,by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact h j hj⟩

theorem MaskPlan.bound_loss (f : K → Bool) (F : K → ℝ) (hx : ∀ i, |F i| ≤ 1)
    (D : Finset K) (hd : ∀ i ∈ P.window, P.divisors i ⊆ D)
    (b : K → K → ℝ) (hb : ∀ i ∈ P.window, ∀ d ∈ D, 0 ≤ b i d)
    (hg : ∀ i ∈ P.active, ∀ d ∈ P.kept i,
      (F i - P.read i d (fun j => f (i + d * j.val)))^2 ≤ b i d)
    (he : ∀ i ∈ P.active, ∀ d ∈ P.divisors i, ∀ j ∈ J, i + d*j ∉ P.eligible → 1 ≤ b i d) :
    P.record.loss f F ≤ P.c * ∑ i ∈ P.window, ∑ d ∈ D, b i d := by
  refine P.record.loss_majorant f F P.divisors (filter_subset _ _) P.nonempty
    (fun i hi => hd i (mem_filter.mp hi).1) (fun _ _ => filter_subset _ _)
    (fun _ _ => rfl) (fun i _ => hx i) P.nonneg (fun _ _ => le_rfl) b hb hg ?_
  intro i hi d hd' hn
  obtain ⟨j,hj,hout⟩ := P.dropped hd' hn
  exact he i hi d hd' j hj hout

end SarnakK.Sampling
