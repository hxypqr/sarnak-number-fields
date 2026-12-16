module

public import SarnakK.DetectKRankStep
public import SarnakK.DetectKInitialBoundsModel

/-! # The one-parameter inverse theorem, central factorization and graph detection -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators commutatorElement

variable {I : Type} [Fintype I] {r B H L M P T d c s q : ℕ}

variable {K : Type} [Field K] [NumberField K]

/-- A single short horizontal row on the original logarithmic subgroup,
with the natural coefficient scales throughout the polynomial path. -/
theorem line (e : Coordinates K) (s : ℕ) : Horizontal.LineEstimate e s := by
  obtain ⟨D,hD,hi⟩ := Scheme.uniform s s (baseLaw s) (baseLaw_pos s)
  refine ⟨fun r => initRate s r * D r,?_,?_,?_⟩
  · intro u hu
    exact ((((hu.add (TowerBound.const 5)).variable_pow hu).add (TowerBound.const _)).add
      (TowerBound.const 2)).mul (hD.1 _ hu)
  · intro r
    exact Nat.mul_pos (by unfold initRate; omega) (hD.2 r)
  intro r B N hb hl X M A _ hc hr U hu hz f hf hf' ψ m ht hh
  rw [pow_mul] at hl ⊢
  have h₁ : B ≤ B^initRate s r := Nat.le_self_pow (by unfold initRate; omega) _
  have h₂ : r+1 ≤ B^initRate s r := by
    have hh' : r ≤ (r+5)^r := exp_dom (by omega) r
    exact (exp_dom hc.two _).trans (Nat.pow_le_pow_right hc.pos (by unfold initRate; omega))
  obtain ⟨hw,hψ⟩ := initial_data hc hr hu hz ht
  have hbig : Large N B (ψ ∘ f) := hh
  exact initial_witness (hi r _ N (hb.trans h₁) h₂ hl _ hr hw _ (initial_path U hf hf') _
    hψ (hbig.raise hc.pos h₁))

/-- Horizontal detection on number-field boxes by line restriction. -/
theorem horizontal (e : Coordinates K) (s : ℕ) : Horizontal.Estimate e s :=
  (line e s).horizontal

/-- Central factorization for the rational polynomial spaces, with
complexity controlled uniformly over the ambient rank. -/
theorem central (e : Coordinates K) (s : ℕ) : CentralEstimate e s :=
  (line e s).central

/-- Unconditional graph detection at every filtration degree. -/
theorem graphs (e : Coordinates K) (s : ℕ) : Lifting.Bundle.Flag.GraphDetection e s :=
  (line e s).graphs

end SarnakK.PrimeTransfer.MarkWave.OneParameter
