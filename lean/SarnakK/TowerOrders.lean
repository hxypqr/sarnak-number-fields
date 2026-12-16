module

public import SarnakK.TowerIntegral
public import SarnakK.MarkWaveStart

/-!
# Restricting the presentation class before invoking the product descent
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


open Malcev MarkWave WeightedDescent.Harmonic

variable {Ψ : ℕ → Presentation → ℕ → Prop} {T : Finset Letter} {u m : ℕ}

def AnyOrder (Ψ : ℕ → Presentation → ℕ → Prop) (p : Presentation) (v : ℕ) :=
  ∃ s, Ψ s p v

def UpTo (Ψ : ℕ → Presentation → ℕ → Prop) (m : ℕ) (p : Presentation) (v : ℕ) :=
  ∃ s ≤ m, Ψ s p v

def InverseOrders (Ψ : ℕ → Presentation → ℕ → Prop) : Prop :=
  ∀ s : ℕ, 2 ≤ s → QuantitativeInverseAt (Ψ s) s

theorem InverseOrders.all (hi : InverseOrders Ψ) : QuantitativeInverseWhere (AnyOrder Ψ) := by
  intro s hs
  obtain ⟨C,hC⟩ := hi s hs
  refine ⟨C,?_⟩
  intro z hz
  obtain ⟨P,hP,ht,h⟩ := hC z hz
  exact ⟨P,hP,fun p hp => ⟨s,ht p hp⟩,h⟩

theorem order_bound (ht : Presented (AnyOrder Ψ) T u) :
    ∃ l, ∀ m ≥ l, Presented (UpTo Ψ m) T u := by
  choose s hs using fun b : ↥T => ht b b.property
  refine ⟨Finset.univ.sup s,?_⟩
  intro m hm b hb
  exact ⟨s ⟨b,hb⟩,(Finset.le_sup (Finset.mem_univ _)).trans hm,hs ⟨b,hb⟩⟩

variable {R : Realizes (AnyOrder Ψ)}

def atOrder (R : Realizes (AnyOrder Ψ)) (m : ℕ) : Realizes (UpTo Ψ m) :=
  fun p v h => R p v ⟨h.choose,h.choose_spec.2⟩

theorem sized_at (h : Sized R) (m : ℕ) : Sized (atOrder R m) :=
  fun p v hp => h p v ⟨hp.choose,hp.choose_spec.2⟩

theorem profile_at (R : Realizes (AnyOrder Ψ))
    (ht : Presented (AnyOrder Ψ) T u) (hm : Presented (UpTo Ψ m) T u) :
    profile (atOrder R m) hm = profile R ht := by
  funext b
  by_cases hb : b ∈ T
  · rw [profile_eq _ _ hb,profile_eq _ _ hb]; rfl
  simp [profile,hb]

theorem order_rows {e : Coordinates K} {A : BallSupply K}
    (hi : InverseOrders Ψ) (hv : QuantitativeKai e)
    (h : Sized R) (hk : ∀ m : ℕ, Starts A e (sized_at h m))
    (ht : Presented (AnyOrder Ψ) T u) :
    RangeRows A e (weightedWaves e T (profile R ht)) := by
  obtain ⟨s,hs,hl⟩ := graded_local e (profile R ht) (T := T)
    (fun b hb => laws_of_integral (h.integral _ _ (ht b hb)))
  obtain ⟨l,ht'⟩ := order_bound ht
  let m := max l (2^s)
  have hm := ht' m (le_max_left _ _)
  have h₂ : 2 ≤ (2:ℕ)^s := by
    exact le_trans (by decide : 2 ≤ (2:ℕ)^2) (Nat.pow_le_pow_right (by decide) hs)
  have hp : QuantitativeProbeAt e (Presented (UpTo Ψ m)) (2^s) :=
    (hi _ h₂).probe h₂ e (fun _ _ hU b hb => ⟨_,le_max_right _ _,hU b hb⟩)
  rw [← profile_at R ht hm]
  apply (hk m).rows hm
  rw [profile_at R ht hm]
  exact probe_of_short_at (by omega : 0 < s) (hl A) hp
    (short_probe A e (hv.counts 2 le_rfl) hv.patterns (by omega))

end SarnakK.Hecke
