module

public import SarnakK.BallSupply
public import SarnakK.TimeMultiplication

/-!
# The observation box for several integral shifts

Its enlargement is independent of the scale. In particular the
dictionary does not have to record separate words for every prime.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology Hecke PrimeTransfer
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] (e : Coordinates K)

theorem raw_centred {r : ℝ} (hr : 0 ≤ r) (x : 𝓞 K) :
    x ∈ centredBox e r ↔ ‖rawTime e x‖ ≤ r := by
  rw [mem_centredBox,pi_norm_le_iff_of_nonneg hr]
  refine forall_congr' fun i => ?_
  change (e x i).natAbs ≤ ⌊r⌋₊ ↔ ‖(e x i : ℝ)‖ ≤ r
  rw [Nat.le_floor_iff hr]
  simp

theorem cube_raw {n : ℕ} {x : 𝓞 K} (hx : x ∈ cube e n) : ‖rawTime e x‖ ≤ n := by
  apply (raw_centred e (Nat.cast_nonneg _) x).mp
  rw [mem_centredBox,Nat.floor_natCast]
  intro i
  obtain ⟨h,h'⟩ := (mem_cube_coords e _ _).mp hx i
  omega

theorem primes_raw (A : BallSupply K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ p ∈ A.T n, ‖rawTime e p‖ ≤ C*n := by
  obtain ⟨c,hc,h⟩ := A.enclosure e
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let S := (Finset.range N).biUnion A.T
  let b := ∑ p ∈ S, ‖rawTime e p‖
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(c : ℝ) + b,by positivity,?_⟩
  intro n p hp
  by_cases hn : N ≤ n
  · have h₁ := (raw_centred e (Nat.cast_nonneg _) p).mp ((hN n hn).2.2.1 hp)
    rw [Nat.cast_mul] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (Nat.cast_nonneg _))
  · have hS : p ∈ S := Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr (not_le.mp hn),hp⟩
    have h₁ : ‖rawTime e p‖ ≤ b := Finset.single_le_sum (fun _ _ => norm_nonneg _) hS
    have h₂ : (1:ℝ) ≤ n := by
      exact_mod_cast (show 1 ≤ n from ((A.full n p).mp hp).1)
    exact h₁.trans ((le_add_of_nonneg_left (Nat.cast_nonneg c)).trans
      (le_mul_of_one_le_right (by positivity) h₂))

set_option maxHeartbeats 1000000 in
theorem observation_box (A : BallSupply K) (s : Finset (𝓞 K)) (j : 𝓞 K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, cube e n ⊆ centredBox e (M*n) ∧
      ∀ t ∈ s, ∀ p ∈ A.T n, ∀ x ∈ cube e n, x + (t-j)*p ∈ centredBox e (M*n) := by
  obtain ⟨C,hC,h⟩ := primes_raw e A
  let D := ∑ t ∈ s, ‖timeMul e (t-j)‖
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hm : 1 ≤ 1 + D*C := le_add_of_nonneg_right (by positivity)
  refine ⟨1 + D*C,hm,fun n => ⟨?_,?_⟩⟩
  · intro x hx
    exact (raw_centred e (by positivity) _).mpr
      ((cube_raw e hx).trans (le_mul_of_one_le_left (by positivity) hm))
  · intro t ht p hp x hx
    have ht' : ‖timeMul e (t-j)‖ ≤ D :=
      Finset.single_le_sum (f := fun t => ‖timeMul e (t-j)‖) (fun _ _ => norm_nonneg _) ht
    rw [raw_centred e (r := (1+D*C)*n) (by positivity),map_add,← timeMul_raw]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add (cube_raw e hx) (((timeMul e (t-j)).le_opNorm _).trans
      (mul_le_mul ht' (h n p hp) (norm_nonneg _) hd))

end SarnakK.OrdinaryLaw
