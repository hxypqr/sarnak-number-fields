module

public import SarnakK.EmptyClass

/-!
# Sliding a fixed block over a growing coordinate cube

The side-length threshold is independent of the bounded observable.
In particular the observable can be chosen after the large cube and
the test on that cube are known.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

theorem cube_slide_block (e : Coordinates K) {B : Finset (𝓞 K)} (hb : B.Nonempty)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ f : 𝓞 K → ℝ, (∀ x, |f x| ≤ 1) →
      (𝔼 x ∈ cube e H, f x) ≤ (𝔼 t ∈ cube e H, 𝔼 x ∈ B, f (t+x)) + ε := by
  have hf : Tendsto (fun R : ℝ => ⌊R⌋₊) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop (n : ℝ)] with R hR
    exact Nat.le_floor hR
  have reg := PrimeClasses.growing_cube_regular e hf
  have hs : ∀ᶠ R : ℝ in atTop, ∀ x ∈ B, ∀ f : 𝓞 K → ℝ, (∀ n, |f n| ≤ 1) →
      |(∑ t ∈ cube e (⌊R⌋₊ + 1), f (t + x)) - ∑ t ∈ cube e (⌊R⌋₊ + 1), f t| ≤
        ε * (cube e (⌊R⌋₊ + 1)).card :=
    (eventually_all_finset B).mpr fun x _ => reg.shift x ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hs)
  filter_upwards [eventually_gt_atTop N] with H hH
  have hi := hN (H-1) (by omega)
  have hp : 1 ≤ H := by omega
  simp only [Nat.floor_natCast, Nat.sub_add_cancel hp] at hi
  have hpos : 0 < ((cube e H).card : ℝ) := by
    have : 0 < H := hp
    rw [card_cube]
    positivity
  intro f h
  have hpoint (x : 𝓞 K) (hx : x ∈ B) :
      (𝔼 t ∈ cube e H, f t) ≤ (𝔼 t ∈ cube e H, f (t+x)) + ε := by
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
      ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hpos]
    have hu := hi x hx f h
    rw [abs_sub_comm] at hu
    exact (le_abs_self _).trans hu
  rw [Finset.expect_comm]
  calc
    _ = 𝔼 _x ∈ B, 𝔼 t ∈ cube e H, f t := (Finset.expect_const hb _).symm
    _ ≤ 𝔼 x ∈ B, ((𝔼 t ∈ cube e H, f (t+x)) + ε) :=
      Finset.expect_le_expect hpoint
    _ = _ := by rw [Finset.expect_add_distrib, Finset.expect_const hb]

theorem cube_slide (e : Coordinates K) {h : ℕ} (hh : 0 < h) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ f : 𝓞 K → ℝ, (∀ x, |f x| ≤ 1) →
      (𝔼 x ∈ cube e H, f x) ≤ (𝔼 t ∈ cube e H, 𝔼 x ∈ cube e h, f (t+x)) + ε :=
  cube_slide_block e (Finset.card_pos.mp (by rw [card_cube]; positivity)) he

end SarnakK
