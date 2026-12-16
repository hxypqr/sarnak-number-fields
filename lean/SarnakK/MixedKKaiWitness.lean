module

public import SarnakK.MixedKKaiPartners

/-!
# The Type I and II geometric obstructions forced by a prime correlation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)

variable {N k : ℕ}

def SecondWitness (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (v : ℝ) :=
  ∃ D : ℕ, 0 < D ∧ ∃ F ⊆ window K (ceilingNorm K N), saving N v * D < (F.card:ℝ) ∧
    ∀ I ∈ F, D ≤ I.absNorm ∧ I.absNorm < 2*D ∧ ManyPartners e N W I v

theorem second_dense (e : Coordinates K) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∀ᶠ N : ℕ in atTop, ∀ W : 𝓞 K → ℂ, (∀ x ∈ centredBox e N, ‖W x‖ ≤ 1) →
      LargeSecond e N W u → SecondWitness e N W v := by
  obtain ⟨w,huw,hwv⟩ := exists_between huv
  have hw := hu.trans huw
  filter_upwards [columns_dense e hu huw,many_partners e hw hwv,saving_gap hw hwv]
    with N hd hp hg W hW h
  obtain ⟨D,hD,F,hF,hc,hb⟩ := hd W hW h
  refine ⟨D,hD,F,hF,?_,fun I hi => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (hg.trans (show saving N w / 5 ≤ saving N w
      by linarith [saving_pos N w])) (Nat.cast_nonneg _)).trans_lt hc
  obtain ⟨h₁,h₂,h₃⟩ := hb I hi
  exact ⟨h₁,h₂,hp W hW I (mem_window.mp (hF hi)).1 h₃⟩

theorem obstruction (e : Coordinates K) {u v : ℝ} (hu : 0 < u)
    (hu' : u < 1/20) (huv : u < v) :
    ∀ᶠ N : ℕ in atTop, ∀ W : 𝓞 K → ℂ, (∀ x ∈ centredBox e N, ‖W x‖ ≤ 1) →
      saving N u < ‖pairing e N (remainder N) W‖ →
      FirstWitness e N W v ∨ SecondWitness e N W v := by
  obtain ⟨w,huw,hwv⟩ := exists_between huv
  have hw := hu.trans huw
  filter_upwards [alternative e hu hu' huw,first_dense e hw hwv,second_dense e hw hwv]
    with N h h₁ h₂ W hW hp
  exact (h W hW hp).imp (h₁ W hW) (h₂ W hW)

end SarnakK.PrimeClasses.Kai.Vaughan
