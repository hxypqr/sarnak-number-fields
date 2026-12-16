module

public import SarnakK.TowerRegularConclusion

/-!
# Coherent realization on overlapping inverse lists

A presentation can occur at several orders, possibly with unrelated
gradings. Choose its model at the least available filtration bound.
This gives a common realization, even when the order bounds are not
monotone and there is no compatibility assumption on the source lists.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse
open Malcev PrimeTransfer PrimeTransfer.MarkWave
open scoped Classical

def Available (s : ℕ) (p : Presentation) (u : ℕ) : Prop :=
  0 < p.degree ∧ p.degree ≤ s ∧ s ≤ u ∧ 1 ≤ p.L ∧ ∃ M : Realization p, NilSize M s u

def family (τ : ℕ → ℕ) (k : ℕ) := Available (τ k)

variable {τ : ℕ → ℕ} {p : Presentation} {u : ℕ}

theorem available_any (h : AnyOrder (family τ) p u) : ∃ s, Available s p u := by
  obtain ⟨k,hk⟩ := h
  exact ⟨τ k,hk⟩

def least (h : AnyOrder (family τ) p u) : ℕ := Nat.find (available_any h)

theorem least_available (h : AnyOrder (family τ) p u) : Available (least h) p u :=
  Nat.find_spec (available_any h)

def realize (τ : ℕ → ℕ) : Realizes (AnyOrder (family τ)) :=
  fun _ _ h => (least_available h).2.2.2.2.choose

theorem realize_size (h : AnyOrder (family τ) p u) :
    NilSize (realize τ p u h) (least h) u :=
  (least_available h).2.2.2.2.choose_spec

theorem sized (τ : ℕ → ℕ) : Sized (realize τ) :=
  fun _ _ h => (realize_size h).mono (least_available h).2.2.1 le_rfl

theorem bounded (τ : ℕ → ℕ) : BoundedOrders (realize τ) := by
  intro m
  refine ⟨(Finset.range (m+1)).sup τ,?_,?_,?_⟩
  · intro p u hp
    have h : AnyOrder (family τ) p u := ⟨hp.choose,hp.choose_spec.2⟩
    have hs : least h ≤ (Finset.range (m+1)).sup τ :=
      (Nat.find_min' (available_any h) (m := τ hp.choose) hp.choose_spec.2).trans
        (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hp.choose_spec.1)))
    exact ⟨(realize_size h).mono hs le_rfl,(least_available h).2.1.trans hs⟩
  · rintro p u ⟨k,_,h⟩
    exact h.2.2.2.1
  rintro p u ⟨k,_,h⟩
  exact h.1

end SarnakK.Hecke.CoordinateInverse
