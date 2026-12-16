module

public import SarnakK.HeckeBridgeSubgroupSmooth

/-!
# Uniform thresholds over ambient dimensions and all subgroup parameters
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X" => F.space.coord

open SubgroupModel

/-- Bound an auxiliary cost on the entire parameter box by evaluating
it at one maximizing triple of sequences. -/
theorem triple_tower {u : ℕ → ℕ} (hu : TowerBound u) (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hf : ∀ a b c : ℕ → ℕ, TowerBound a → TowerBound b → TowerBound c →
      TowerBound (fun n => f n (a n) (b n) (c n))) :
    ∃ v : ℕ → ℕ, TowerBound v ∧ ∀ n a b c,
      a ≤ u n → b ≤ u n → c ≤ u n → f n a b c ≤ v n := by
  let I (n : ℕ) := Fin (u n+1) × Fin (u n+1) × Fin (u n+1)
  let cost (n : ℕ) (i : I n) := f n i.1 i.2.1 i.2.2
  have h (n) : ∃ i : I n, ∀ j, cost n j ≤ cost n i := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (cost n) Finset.univ_nonempty
    exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩
  choose i hi using h
  refine ⟨fun n => cost n (i n),hf (fun n => (i n).1) (fun n => (i n).2.1)
    (fun n => (i n).2.2)
    (hu.mono fun n => Nat.le_of_lt_succ (i n).1.isLt)
    (hu.mono fun n => Nat.le_of_lt_succ (i n).2.1.isLt)
    (hu.mono fun n => Nat.le_of_lt_succ (i n).2.2.isLt),?_⟩
  intro n a b c ha hb hc
  exact hi n (⟨a,Nat.lt_succ_of_le ha⟩,⟨b,Nat.lt_succ_of_le hb⟩,⟨c,Nat.lt_succ_of_le hc⟩)

theorem before_transport (z s C : ℕ) {u D b J Q : ℕ → ℕ} (hu : TowerBound u)
    (hD : TowerBound D) (hb : TowerBound b) (hJ : TowerBound J) (hQ : TowerBound Q) :
    ∃ v : ℕ → ℕ, TowerBound v ∧ ∀ n, 0 < v n ∧ u n ≤ v n ∧ b n ≤ v n ∧
      J n * u n ≤ v n ∧ ∀ k ≤ u n,
      smoothThreshold s z k (MarkWave.conjugateCost k s k) (Q n) ≤ v n ∧
      scaleCost z s k (Q n) C (u n) (D n) ≤ v n ∧ rationalBound s k (Q n) (u n) ≤ v n := by
  have hs := TowerBound.const s
  obtain ⟨v,hv,h⟩ := triple_tower hu (fun n k _ _ =>
    max (smoothThreshold s z k (MarkWave.conjugateCost k s k) (Q n))
      (max (scaleCost z s k (Q n) C (u n) (D n)) (rationalBound s k (Q n) (u n))))
    (fun k _ _ hk _ _ => (smoothThreshold_tower z hs hk (conjugate_tower hk hs hk) hQ).maximum
      ((scaleCost_tower z hs hk hQ (TowerBound.const C) hu hD).maximum
        (rationalBound_tower hs hk hQ hu)))
  refine ⟨_,((((TowerBound.const 1).maximum hu).maximum hb).maximum (hJ.mul hu)).maximum hv,?_⟩
  intro n
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro k hk
  exact (max_le_iff.trans (and_congr_right fun _ => max_le_iff)).mp
    ((h n k k k hk hk hk).trans (le_max_right _ _))

theorem after_transport (z s C : ℕ) {u Y : ℕ → ℕ} (hu : TowerBound u) (hY : TowerBound Y) :
    ∃ v : ℕ → ℕ, TowerBound v ∧ ∀ n, u n ≤ v n ∧
      (∀ r ≤ u n, r * (Y n).factorial ≤ v n) ∧
      ∀ k b W, k ≤ u n → b ≤ u n → W ≤ u n →
        embeddingLip z k s b C W (Y n) ≤ v n := by
  obtain ⟨v,hv,h⟩ := triple_tower hu (fun n k b W => embeddingLip z k s b C W (Y n))
    (fun k b W hk hb hW => embeddingLip_tower z (TowerBound.const s) hk hb
      (TowerBound.const C) hW hY)
  have hf := (variable_power hY hY).mono (fun n => Nat.factorial_le_pow _)
  refine ⟨_,hu.maximum ((hu.mul hf).maximum hv),?_⟩
  intro n
  exact ⟨le_max_left _ _,fun _ hr =>
    (Nat.mul_le_mul_right _ hr).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun k b W hk hb hW => (h n k b W hk hb hW).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem exceptional_cost {N U V : ℕ} (hu : 0 < U) (hv : 0 < V) (h : N*U ≤ V) :
    (N:ℝ)*(V:ℝ)⁻¹ ≤ (U:ℝ)⁻¹ := by
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
