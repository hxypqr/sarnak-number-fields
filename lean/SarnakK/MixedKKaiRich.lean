module

public import SarnakK.MixedKKaiRates
public import SarnakK.MixedKKaiDyadic

/-!
# Many large Type I rows and many high-correlation Type II columns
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

def DenseRows (S : Finset IdlK) (t : IdlK → ℝ) (δ : ℝ) :=
  ∃ D : ℕ, 0 < D ∧ ∃ F ⊆ S, δ * D < (F.card:ℝ) ∧
    ∀ I ∈ F, D ≤ I.absNorm ∧ I.absNorm < 2*D ∧ δ < t I

theorem dense_of_harmonic (K : Type) [Field K] [NumberField K] {u v : ℝ}
    (hu : 0 < u) (huv : u < v) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ S ⊆ window K (ceilingNorm K N),
      ∀ t : Ideal (𝓞 K) → ℝ, (∀ I ∈ S, t I ≤ Real.log (N:ℝ)^k) →
        saving N u < harmonic S t → DenseRows S t (saving N v) := by
  obtain ⟨w,huw,hwv⟩ := exists_between huv
  have hw := hu.trans huw
  filter_upwards [harmonic_large K hu huw k,dyadic K hw hwv,saving_gap hw hwv]
    with N h₁ h₂ hg S hs t ht h
  have hm := h₁ S hs t ht h
  obtain ⟨D,hD,F,hF,hc,hb⟩ := h₂ _ ((Finset.filter_subset _ S).trans hs) hm
  refine ⟨D,hD,F,hF.trans (Finset.filter_subset _ S),hc,fun I hi => ?_⟩
  have h₃ : saving N v ≤ saving N w := hg.trans (by linarith [saving_pos N w])
  exact ⟨(hb I hi).1,(hb I hi).2,h₃.trans_lt (Finset.mem_filter.mp (hF hi)).2⟩

def FirstWitness (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (v : ℝ) :=
  ∃ j < ceilingNorm K N, DenseRows (window K ((splitAt K N)^2))
    (firstRate e N W j) (saving N v)

theorem first_dense (e : Coordinates K) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∀ᶠ N : ℕ in atTop, ∀ W : 𝓞 K → ℂ, (∀ x ∈ centredBox e N, ‖W x‖ ≤ 1) →
      LargeFirst e N W u → FirstWitness e N W v := by
  filter_upwards [packed e,split_le K,dense_of_harmonic K hu huv 1]
    with N hp hsplit h W hW hm
  obtain ⟨j,hj,h₀⟩ := hm
  rw [firstMass_eq] at h₀
  refine ⟨j,hj,h _ ?_ _ (fun I hi => firstRate_upper hp hW (mem_window.mp hi).1 j) h₀⟩
  intro I hi
  obtain ⟨hi',hs⟩ := mem_window.mp hi
  exact mem_window.mpr ⟨hi',hs.trans hsplit⟩

theorem columns_dense (e : Coordinates K) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∀ᶠ N : ℕ in atTop, ∀ W : 𝓞 K → ℂ, (∀ x ∈ centredBox e N, ‖W x‖ ≤ 1) →
      LargeSecond e N W u →
        DenseRows (window K (ceilingNorm K N)) (gramRate e N W) (saving N v) := by
  obtain ⟨w,huw,hwv⟩ := exists_between huv
  obtain ⟨k,hk⟩ := few_generators e
  filter_upwards [packed e,hk,dense_of_harmonic K (hu.trans huw) hwv (k+2+3),
    total_bound K,saving_once hu huw (k+2),logN_tendsto.eventually (eventually_ge_atTop 0)]
    with N hp hf h ht hb hl W hW hm
  refine h _ (Finset.Subset.refl _) _
    (fun I hi => gramRate_upper hl hp hf ht hW (mem_window.mp hi).1) ?_
  by_contra! hn
  have hu' := (secondMass_upper hl hp hf hW).trans
    ((mul_le_mul_of_nonneg_left hn (pow_nonneg hl _)).trans hb)
  exact (not_lt_of_ge (hu'.trans (by linarith [saving_pos N u]))) hm

end SarnakK.PrimeClasses.Kai.Vaughan
