module

public import SarnakK.MixedKKaiThreshold
public import SarnakK.KaiKTypePacking
public import SarnakK.KaiKGeneratorCount

/-!
# Packing and disjointness of Type II generator fibers
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open OrdinaryLaw Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)

variable {N k : ℕ}

def boxSize (e : Coordinates K) (N : ℕ) : ℝ := (centredBox e N).card

def multiples (e : Coordinates K) (N : ℕ) (I : IdlK) :=
  (centredBox e N).filter fun x => x ≠ 0 ∧ I ∣ Ideal.span {x}

def fiber (e : Coordinates K) (N : ℕ) (C : IdlK) :=
  (centredBox e N).filter fun x => x ≠ 0 ∧ Ideal.span {x} = C

def Packed (e : Coordinates K) (N : ℕ) :=
  ∀ I : IdlK, I ≠ 0 →
    ((multiples e N I).card:ℝ) ≤ Real.log (N:ℝ) * boxSize e N / weight I

def FewGenerators (e : Coordinates K) (N k : ℕ) :=
  ∀ C : IdlK, ((fiber e N C).card:ℝ) ≤ Real.log (N:ℝ)^k

variable {e : Coordinates K} {W : 𝓞 K → ℂ} {I J : Ideal (𝓞 K)}

theorem boxSize_pos (e : Coordinates K) (N : ℕ) : 0 < boxSize e N := by
  rw [boxSize,centredBox_card]
  positivity

theorem boxSize_lower (e : Coordinates K) (N : ℕ) : (N:ℝ)^dK ≤ boxSize e N := by
  rw [boxSize,centredBox_card,Nat.floor_natCast,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_cast; omega) _

theorem packed (e : Coordinates K) : ∀ᶠ N : ℕ in atTop, Packed e N := by
  obtain ⟨C,hC,h⟩ := typeI_packing e
  filter_upwards [h,logN_tendsto.eventually (eventually_ge_atTop C)] with N hN hL I hi
  exact (hN I hi).trans (div_le_div_of_nonneg_right (mul_le_mul hL
    (boxSize_lower ..) (by positivity) (hC.le.trans hL)) (Nat.cast_nonneg _))

theorem few_generators (e : Coordinates K) :
    ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, FewGenerators e N k := generator_count e

theorem subsum_bound (hW : ∀ x ∈ centredBox e N, ‖W x‖ ≤ 1)
    (p : 𝓞 K → Prop) [DecidablePred p] :
    ‖∑ x ∈ centredBox e N with p x, W x‖ ≤
      (((centredBox e N).filter p).card:ℝ) := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum
    (fun x hx => hW x (Finset.mem_filter.mp hx).1)).trans ?_)
  simp

theorem firstRow_bound (hW : ∀ x ∈ centredBox e N, ‖W x‖ ≤ 1) (j : ℕ) (I : IdlK) :
    ‖firstRow e N W j I‖ ≤ (multiples e N I).card := by
  refine (subsum_bound hW _).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro x hx
  obtain ⟨hx,hne,hi,_⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx,hne,hi⟩

theorem longPairs_bound (hW : ∀ x ∈ centredBox e N, ‖W x‖ ≤ 1) (I J : IdlK) :
    ‖longPairs e N W I J‖ ≤ (fiber e N (I*J)).card := by
  unfold longPairs
  split
  · exact subsum_bound hW _
  rw [norm_zero]
  exact Nat.cast_nonneg _

theorem longPairs_nonempty (h : longPairs e N W I J ≠ 0) :
    splitAt K N < I.absNorm ∧ splitAt K N < J.absNorm ∧
      ∃ x ∈ centredBox e N, x ≠ 0 ∧ Ideal.span {x} = I*J := by
  unfold longPairs at h
  split at h
  · next hh =>
    obtain ⟨x,hx,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨hh.1,hh.2,x,Finset.mem_filter.mp hx⟩
  contradiction

theorem longPairs_sum (hW : ∀ x ∈ centredBox e N, ‖W x‖ ≤ 1)
    (hJ : J ≠ 0) (S : Finset IdlK) :
    ∑ I ∈ S, ‖longPairs e N W I J‖ ≤ ((multiples e N J).card:ℝ) := by
  refine (Finset.sum_le_sum (fun I _ => longPairs_bound hW I J)).trans ?_
  rw [← Nat.cast_sum,Nat.cast_le,← Finset.card_biUnion]
  · refine Finset.card_le_card fun x hx => ?_
    obtain ⟨I,_,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hx,hne,he⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx,hne,he.symm ▸ dvd_mul_left _ _⟩
  intro I _ I' _ hne
  refine Finset.disjoint_left.mpr fun x hx hx' => hne (mul_right_cancel₀ hJ ?_)
  exact (Finset.mem_filter.mp hx).2.2.symm.trans (Finset.mem_filter.mp hx').2.2

theorem positive_weight (hi : I ≠ 0) : 0 < weight I :=
  Nat.cast_pos.mpr (norm_pos hi)

theorem longPairs_cut (hp : Packed e N) (h : longPairs e N W I J ≠ 0) :
    weight I * weight J ≤ Real.log (N:ℝ) * boxSize e N := by
  obtain ⟨_,_,x,hx,hne,he⟩ := longPairs_nonempty h
  have hC : I*J ≠ 0 := he ▸ mt Ideal.span_singleton_eq_bot.mp hne
  have h₁ : (1:ℝ) ≤ (multiples e N (I*J)).card :=
    Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hne,he.symm.dvd⟩⟩)
  have h₂ := (le_div_iff₀ (positive_weight hC)).mp (h₁.trans (hp _ hC))
  simpa only [one_mul,weight,map_mul,Nat.cast_mul] using h₂

end SarnakK.PrimeClasses.Kai.Vaughan
