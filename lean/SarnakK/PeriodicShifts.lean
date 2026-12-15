module

public import SarnakK.Field

/-!
# Separating copies of a shift pattern inside a period lattice

For a fixed finite set of shifts, take arbitrarily many translates by
multiples of the period. The base step can avoid all collisions at once.
Every cross term is then a correlation on a nonempty set of even size,
regardless of the parity of the original pattern.
-/

@[expose] public section

namespace SarnakK
open Filter Topology
open scoped Classical NumberField

variable {K ι : Type} [Field K] [NumberField K]

theorem separate_shift_patterns (s : Finset ι) (d : ι → 𝓞 K)
    (p : ℕ) (hp : 0 < p) (m : ℕ) :
    ∃ t : Fin m → 𝓞 K, ∀ i j : Fin m, i ≠ j →
      Disjoint (s.image fun k => (p : 𝓞 K) * t i + d k)
        (s.image fun k => (p : 𝓞 K) * t j + d k) := by
  let J := {v : Fin m × Fin m // v.1 ≠ v.2}
  let D := Set.range (fun kl : s × s => d kl.2 - d kl.1)
  let a := fun v : J => (p : 𝓞 K) * ((v.val.1.val : 𝓞 K) - (v.val.2.val : 𝓞 K))
  have ha (v : J) : a v ≠ 0 := by
    have hv : v.val.1.val ≠ v.val.2.val := fun h => v.property (Fin.ext h)
    exact mul_ne_zero (by exact_mod_cast hp.ne') (sub_ne_zero.mpr (by exact_mod_cast hv))
  let bad := fun v : J => (fun z => a v * z) ⁻¹' D
  have hbad (v : J) : (bad v).Finite := by
    have hi : Function.Injective (fun z => a v * z) := fun _ _ h => mul_left_cancel₀ (ha v) h
    exact Set.Finite.preimage hi.injOn (Set.finite_range _)
  obtain ⟨z, hz⟩ := (Set.finite_iUnion hbad).exists_notMem
  let t := fun i : Fin m => (i.val : 𝓞 K) * z
  refine ⟨t, ?_⟩
  intro i j hij
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨l, hl, heq⟩ := Finset.mem_image.mp hy
  let v : J := ⟨(i, j), hij⟩
  apply hz
  refine Set.mem_iUnion.mpr ⟨v, ?_⟩
  change a v * z ∈ D
  refine ⟨(⟨k, hk⟩, ⟨l, hl⟩), ?_⟩
  change (p : 𝓞 K) * t j + d l = (p : 𝓞 K) * t i + d k at heq
  change d l - d k = (p : 𝓞 K) * ((i.val : 𝓞 K) - (j.val : 𝓞 K)) * z
  calc
    _ = ((p : 𝓞 K) * t j + d l) - ((p : 𝓞 K) * t j + d k) := by ring
    _ = _ := by rw [heq]; unfold t; ring

theorem disjoint_shift_blocks {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ}
    (h : EvenCorrelations A W (weight .liouville)) (s : Finset ι) (hs : s.Nonempty)
    (d : ι → 𝓞 K) (hd : Set.InjOn d ↑s) (p : ℕ) (hp : 0 < p) (m : ℕ) :
    ∃ t : Fin m → 𝓞 K, ∀ i j : Fin m, i ≠ j →
      Tendsto (fun R : ℝ => (∑ n ∈ A R,
        (∏ k ∈ s, weight .liouville (n + (p : 𝓞 K) * t i + d k)) *
        (∏ k ∈ s, weight .liouville (n + (p : 𝓞 K) * t j + d k))) / W R)
          atTop (𝓝 0) := by
  obtain ⟨t, ht⟩ := separate_shift_patterns s d p hp m
  let u := fun (i : Fin m) (k : ι) => (p : 𝓞 K) * t i + d k
  have hi (i : Fin m) : Set.InjOn (u i) ↑s :=
    fun _ hk _ hl heq => hd hk hl (add_left_cancel heq)
  refine ⟨t, ?_⟩
  intro i j hij
  have hdij : Disjoint (s.image (u i)) (s.image (u j)) := ht i j hij
  have hne : (s.image (u i) ∪ s.image (u j)).Nonempty := by
    obtain ⟨k, hk⟩ := hs
    exact ⟨u i k, Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hk))⟩
  have hev : Even (s.image (u i) ∪ s.image (u j)).card := by
    rw [Finset.card_union_of_disjoint hdij, Finset.card_image_of_injOn (hi i),
      Finset.card_image_of_injOn (hi j)]
    exact ⟨s.card, rfl⟩
  refine (h _ hne hev).congr' (Eventually.of_forall fun R => ?_)
  refine congrArg (fun r : ℝ => r / W R) (Finset.sum_congr rfl fun n _ => ?_)
  rw [Finset.prod_union hdij, Finset.prod_image (hi i), Finset.prod_image (hi j)]
  simp only [u, add_assoc]

end SarnakK
