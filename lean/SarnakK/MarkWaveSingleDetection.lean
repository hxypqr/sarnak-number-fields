module

public import SarnakK.MarkWaveDetectionList

/-!
# Pointwise central factorizations suffice for uniform detection
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open NumberField Malcev Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {s : ℕ}

def SingleDetection (e : Coordinates K) (s : ℕ) : Prop :=
  ∀ u : ℕ → ℕ, TowerBound u → (∀ n, 0 < u n) →
    ∃ t b Q : ℕ → ℕ, TowerBound t ∧ TowerBound b ∧ TowerBound Q ∧
      ∀ n L, t n ≤ L → 0 < L →
      ∀ {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G],
      ∀ {S : Bundle K G B} {d k : ℕ} (F : Flag e S (d+1) k s),
        F.Arithmetic → k ≤ u n →
        ∀ g, S.Signal e F.line L (shiftCost k s k) (u n) g →
          ∃ m ≤ b n, ∃ y : SubgroupModel F m, y.Detects L (Q n) g

theorem SingleDetection.detections (h : SingleDetection e s) : Detections e s := by
  intro u hu hu'
  obtain ⟨t,b,Q,ht,hb,hQ,ha⟩ := h u hu hu'
  refine ⟨t,b,_,Q,ht,hb,listCost_tower (TowerBound.const s) hb hu,hQ,?_⟩
  intro n L htL hL G B _ _ _ _ S d k F hF hk
  obtain ⟨I,_,m,y,hI,hm,hy⟩ := F.finite_list (b n)
  refine ⟨I,inferInstance,m,y,hI.trans ?_,hm,?_⟩
  · unfold listCost
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hk)
  intro g hg
  obtain ⟨a,ha,z,hz⟩ := ha n L htL hL F hF hk g hg
  exact hy g ha z hz

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
