module

public import SarnakK.MarkWaveGraphDetection
public import SarnakK.MarkWaveLieGraph
public import SarnakK.MarkWavePlaneHeight

/-!
# Uniform detection from a central factorization through a rational Lie plane
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open NumberField Malcev Hecke Interpolation OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {s : ℕ}

def LieDetection (e : Coordinates K) (s : ℕ) : Prop :=
  ∀ u : ℕ → ℕ, TowerBound u → (∀ n, 0 < u n) →
    ∃ t b Q : ℕ → ℕ, TowerBound t ∧ TowerBound b ∧ TowerBound Q ∧
      ∀ n L, t n ≤ L → 0 < L →
      ∀ {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G],
      ∀ {S : Bundle K G B} {d k : ℕ} (F : Flag e S (d+1) k s),
        F.Arithmetic → k ≤ u n →
        ∀ g, S.Signal e F.line L (shiftCost k s k) (u n) g →
          ∃ H : Subgroup G, (∀ t, F.line.z t ∈ H → t = 0) ∧
            PlaneHeight (b n) (Set.range fun x : ↥H => F.logarithm x.val) ∧
            ∃ ε ∈ S.paths, ∃ γ ∈ S.paths,
            (PositiveSmooth e L (Q n) ε ∧ ε 0 = 1) ∧
            PositiveRational e F.space.coord (Q n) γ ∧
            ∀ x, PositiveBox e L x → (ε x)⁻¹ * g x * (γ x)⁻¹ ∈ H

theorem log_budget {u : ℕ → ℕ} (s : ℕ) (hu : TowerBound u) :
    ∃ z : ℕ → ℕ, TowerBound z ∧ ∀ n k, k ≤ u n → logCost s k ≤ z n := by
  let T n := Finset.range (u n+1)
  have ht (n) : (T n).Nonempty := ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  choose i hi hm using fun n => Finset.exists_max_image (T n) (logCost s) (ht n)
  have hh : TowerBound i := hu.mono fun n => Nat.le_of_lt_succ (Finset.mem_range.mp (hi n))
  exact ⟨_,logCost_tower s hh,fun n k hk => hm n k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩

set_option maxHeartbeats 600000 in
theorem LieDetection.graphs (h : LieDetection e s) : GraphDetection e s := by
  intro u hu hu'
  obtain ⟨t,b,Q,ht,hb,hQ,ha⟩ := h u hu hu'
  obtain ⟨z,hz,hl⟩ := log_budget s hu
  let B n := u n + z n + b n
  have hB : TowerBound B := (hu.add hz).add hb
  refine ⟨t,_,Q,ht,substitutionCost_tower (TowerBound.const s) (planeCost_tower hB),hQ,?_⟩
  intro n L htL hL G J _ _ _ _ S d k F hF hk g hg
  obtain ⟨H,hfree,hplane,ε,hε,γ,hγ,hs,hq,hc⟩ := ha n L htL hL F hF hk g hg
  have hk' : k ≤ B n := by unfold B; omega
  have hb' : b n ≤ B n := Nat.le_add_left _ _
  have hz' : logCost s k ≤ B n := (hl n k hk).trans (by unfold B; omega)
  have hs' := (hF.degree_pos (.inr (Fin.last d))).trans_le (F.grade_bound _)
  let D := hF.chart.enlarge (hz'.trans (le_planeCost _))
  have hp : PlaneHeight (B n) (Set.range (D.points H)) := hplane.mono hb'
  have hi : Function.Injective (D.points H) := fun _ _ he => Subtype.ext (D.X.injective he)
  obtain ⟨C⟩ := PlaneHeight.split F.space.degree hp (F.card.trans hk') (hF.pos.trans_le hk') hs' hi
  refine ⟨D.graph H hF (hk'.trans (le_planeCost _)) hfree C,ε,hε,γ,hγ,hs,hq,fun x hx => ?_⟩
  exact ⟨⟨_,hc x hx⟩,rfl⟩

theorem LieDetection.detections (h : LieDetection e s) : Detections e s :=
  h.graphs.detections

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
