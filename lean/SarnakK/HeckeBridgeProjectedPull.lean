module

public import SarnakK.HeckeBridgeProjectedSizes

/-!
# Uniform pullback bounds for every residue of each prime in a cell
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

open Transport
variable {q W C Z N V : ℕ} {x y : 𝓞 K → B}

open Frequency

def Expansion (e : Coordinates K) (P : Finset (𝓞 K)) (i C : ℕ) : Prop :=
  ∀ a : ↥P, ‖timeMul e a.val‖ ≤ (C:ℝ)*(2^i:ℕ)

theorem expansion (e : Coordinates K) :
    ∃ C : ℕ, ∀ {A : BallSupply K} {i} {ξ c : ℝ} {P}, A.Cell i ξ c P → Expansion e P i C := by
  obtain ⟨T,hT⟩ := timeMul_extension e
  refine ⟨⌈‖T‖ * 2⌉₊,?_⟩
  intro A i ξ c P hc a
  have h : ‖arch K a.val‖ ≤ (2:ℝ)*(2^i:ℕ) := by
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    refine Finset.sup'_le _ _ ?_
    intro v _
    rw [show mixedEmbedding.normAtPlace v (arch K a.val) = v (a.val:K)
      from mixedEmbedding.normAtPlace_apply v (a.val:K),← InfinitePlace.norm_embedding_eq]
    exact (scaled_arch_bounds (by positivity : 0 < 2^i)
      (A.scaled _ _ (hc.1 a.property)) v.embedding).2
  rw [← hT]
  refine (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

variable {a : ↥P} {r : PrimeAlphabet P a}

theorem expanded_site (hc : Expansion e P i C) (hh : 0 < h)
    {t : 𝓞 K} (ht : PositiveBox e h t) :
    ‖rawTime e (site (origin e (2^i*h) P a r) a.val t)‖ ≤ (↑(1+C):ℝ)*(2^i*h:ℕ) := by
  rw [site,map_add,← timeMul_raw]
  apply (norm_add_le _ _).trans
  have ho := origin_mem e P a r (by positivity : 0 < 2^i*h)
  have hm := ((timeMul e a.val).le_opNorm (rawTime e t)).trans
    (mul_le_mul (hc a) ht.raw (norm_nonneg _) (by positivity))
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  refine add_le_add ?_ (hm.trans_eq ?_)
  · exact cube_raw e ho
  rw [Nat.cast_mul,mul_assoc]


def pullSize (z s C W : ℕ) := W + boxNat s z (1+C)*W

theorem pullSize_tower {s C W : ℕ → ℕ} (z : ℕ) (hs : TowerBound s)
    (hC : TowerBound C) (hW : TowerBound W) :
    TowerBound (fun n => pullSize z (s n) (C n) (W n)) :=
  hW.add ((boxNat_tower hs (TowerBound.const z) ((TowerBound.const 1).add hC)).mul hW)

theorem pull_smooth (hc : Expansion e P i C) (hh : s+1 ≤ h)
    (hx : (F.pack (2^i*h) W).smooth x) :
    (F.pack h (pullSize dK s C W)).smooth (restrict e (2^i*h) P a r x) := by
  obtain ⟨f,hf,he,hv⟩ := hx
  obtain ⟨_,_,_,hg⟩ := F.grades
  let b := origin e (2^i*h) P a r
  refine ⟨_,hg.affine hf b a.val,fun t => he _,?_⟩
  intro t ht
  have hh' : s+1 ≤ 2^i*h := hh.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h₂ := hv.box (F.profile hf) hh' (Nat.cast_nonneg (1+C)) (Nat.cast_nonneg _)
    (show (↑((1+C)*(2^i*h)):ℝ) ≤ (↑(1+C):ℝ)*(2^i*h:ℕ) by rw [Nat.cast_mul])
  refine (h₂ _ (show ‖rawTime e (site b a.val t)‖ ≤ (↑((1+C)*(2^i*h)):ℝ) by
    rw [Nat.cast_mul]; exact expanded_site hc (by omega) ht)).trans ?_
  rw [← box_cast,← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_add_left _ _)

theorem pull_rational (hx : (F.pack (2^i*h) W).rational x) :
    (F.pack h (pullSize dK s C W)).rational (restrict e (2^i*h) P a r x) := by
  obtain ⟨f,hf,he,hv⟩ := hx
  obtain ⟨_,_,_,hg⟩ := F.grades
  let b := origin e (2^i*h) P a r
  apply pack_increase (W := W) _ (Nat.le_add_right _ _)
  exact ⟨_,hg.affine hf b a.val,fun t => he _,hv.affine b a.val⟩

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
