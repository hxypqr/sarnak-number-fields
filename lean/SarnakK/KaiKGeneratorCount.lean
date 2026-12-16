module

public import SarnakK.KaiKGeneratorPlace

/-!
# A uniform bound on associates in a box

Generators of the same ideal in one logarithmic cell have integral
ratios of bounded size at every embedding. Only a fixed finite set of
ratios is possible.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {N : ℕ}
local notation "dK" => Module.finrank ℚ K

namespace Generator

theorem finite_ratios (K : Type) [Field K] [NumberField K] :
    ∃ T : Finset (𝓞 K), ∀ z : 𝓞 K, (∀ w : InfinitePlace K, w (z:K) ≤ Real.exp 1) → z ∈ T := by
  have h : {z : 𝓞 K | ∀ w : InfinitePlace K, w (z:K) ≤ Real.exp 1}.Finite := by
    refine Set.Finite.of_injOn (f := algebraMap (𝓞 K) K) ?_
      RingOfIntegers.coe_injective.injOn (Embeddings.finite_of_norm_le K ℂ (Real.exp 1))
    intro z hz
    exact ⟨SetLike.coe_mem z,fun φ => hz (InfinitePlace.mk φ)⟩
  exact ⟨h.toFinset,fun _ hz => h.mem_toFinset.mpr hz⟩

theorem ratio_bound {x y z : 𝓞 K} (hx : Inside N x) (hy : Inside N y)
    (he : label N x = label N y) (hz : x = y*z) (w : InfinitePlace K) :
    w (z:K) ≤ Real.exp 1 := by
  have hz' : z ≠ 0 := right_ne_zero_of_mul (hz ▸ hx.1 : y*z ≠ 0)
  have hc := compare hx hy he w
  have hd : w (x:K) = w (y:K) * w (z:K) := by
    rw [hz]
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul]
  rw [hd,Real.log_mul (place_pos w hy.1).ne' (place_pos w hz').ne'] at hc
  exact (Real.log_le_iff_le_exp (place_pos w hz')).mp (by linarith only [hc])

theorem cell_bound {B T : Finset (𝓞 K)}
    (ht : ∀ z : 𝓞 K, (∀ w : InfinitePlace K, w (z:K) ≤ Real.exp 1) → z ∈ T)
    (hb : ∀ x ∈ B, Inside N x)
    (hi : ∀ x ∈ B, ∀ y ∈ B, Ideal.span {x} = Ideal.span {y})
    (hl : ∀ x ∈ B, ∀ y ∈ B, label N x = label N y) :
    B.card ≤ T.card := by
  by_cases h : B.Nonempty
  · obtain ⟨y,hy⟩ := h
    refine Finset.card_le_card_of_surjOn (fun z => y*z) ?_
    intro x hx
    have hm : x ∈ Ideal.span {y} := (hi x hx y hy) ▸ Ideal.subset_span (Set.mem_singleton x)
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hm
    exact ⟨z,ht z (ratio_bound (hb x hx) (hb y hy) (hl x hx y hy) hz),hz.symm⟩
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem label_count (K : Type) [Field K] [NumberField K] (c : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (c:ℝ) * (length K N:ℝ) ^ Fintype.card (InfinitePlace K) ≤
        Real.log (N:ℝ) ^ (Fintype.card (InfinitePlace K)+1) := by
  let h := Fintype.card (InfinitePlace K)
  let D := (2:ℝ)*Module.finrank ℚ K + 1
  filter_upwards [logN_tendsto.eventually (eventually_ge_atTop 1),
    logN_tendsto.eventually (eventually_ge_atTop ((c:ℝ)*D^h))] with N hl hd
  change 1 ≤ Real.log (N:ℝ) at hl
  have h₀ := zero_lt_one.trans_le hl
  have hL : (length K N:ℝ) ≤ D*Real.log (N:ℝ) := by
    unfold length D
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add (Nat.floor_le (by positivity)) hl
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hL _)
    (Nat.cast_nonneg c)).trans ?_
  rw [mul_pow,← mul_assoc,pow_succ,mul_comm _ (Real.log (N:ℝ))]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

end Generator

open Generator

theorem generator_count (e : Coordinates K) :
    ∃ c : ℕ, ∀ᶠ N : ℕ in atTop, ∀ I : Ideal (𝓞 K),
      (((centredBox e N).filter (fun x => x ≠ 0 ∧ Ideal.span {x} = I)).card : ℝ) ≤
        Real.log (N:ℝ)^c := by
  obtain ⟨T,ht⟩ := finite_ratios K
  refine ⟨Fintype.card (InfinitePlace K)+1,?_⟩
  filter_upwards [inside_box e,label_count K T.card] with N hN hL I
  let B := (centredBox e N).filter (fun x => x ≠ 0 ∧ Ideal.span {x} = I)
  have h : B.card ≤ T.card * (Finset.univ :
      Finset (InfinitePlace K → Fin (Generator.length K N))).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f:=label N)
      (fun x _ => Finset.mem_univ _) _ (fun a _ => ?_)
    refine cell_bound (N:=N) ht ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx,hne,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
      exact hN x hx hne
    · intro x hx y hy
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.2.symm
    intro x hx y hy
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin] at h
  exact le_trans (Nat.cast_le.mpr h) (by simpa only [Nat.cast_mul,Nat.cast_pow] using hL)

end SarnakK.PrimeClasses.Kai.Vaughan
