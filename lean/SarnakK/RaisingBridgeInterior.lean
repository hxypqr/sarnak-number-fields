module

public import SarnakK.RaisingBridgeTowerRaise

/-!
# Simultaneous lifts on all interior levels

At a fixed terminal height the number of budgets and levels is
finite. The dyadic threshold may depend on the required tolerance,
while the energy bound is fixed before the cell mass is specified.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Amplification

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}

def InteriorLift (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (A : BallSupply K)
    (J H k i n j : ℕ) (L b c C G ε u : ℝ) : Prop :=
  ∀ {h : ℕ} {Y ξ a : ℝ} {P : Finset (𝓞 K)} {r : InfinitePlace K → ℝ},
    ShortScale K i h Y → TowerGeometry e J H L a b Y → ProfileBound r 2 → A.Cell i ξ c P →
    (∀ p ∈ P, WithinProfile r a (2^i : ℕ) p) →
    ∀ X : 𝓞 K → ℂ, WaveCost (towerAtoms e S r J i h k L a Y (2*n) (j+1)) u X →
    ∃ X' : 𝓞 K → ℂ, WaveCost (towerAtoms e S r J i h k L a Y (2*n+1) (j+2)) (C*u) X' ∧
      Nonempty (RoundedLift P X X' ε G)

set_option maxHeartbeats 1200000 in
theorem CutModel.interior (model : CutModel e S) (apx : CellCutApproximation A e S)
    {L b : ℝ} (hL : 1 < L) (hb : 0 < b)
    {J : ℕ} {B R η : ℝ} (hR : 0 < R) (d : Parameters J B R η) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      ∃ G : ℝ, 0 ≤ G ∧ ∀ (k : ℕ) {ε c : ℝ}, 0 < ε → 0 < c →
      ∀ᶠ i : ℕ in atTop, ∀ n < d.N+J, ∀ j < J,
        InteriorLift e S A J (2*(d.N+J)) k i n j L b c C G ε
          (waveBudget C (d.δ^2) R⁻¹ n) := by
  obtain ⟨C₀,R₀,hC₀,hR₀,hlift⟩ := model.tower_raise apx hL hb J
  refine ⟨C₀,hC₀,?_⟩
  intro C hC
  have hc := zero_lt_one.trans_le (hC₀.trans hC)
  let f := waveBudget C (d.δ^2) R⁻¹
  have hq := sq_pos_of_pos d.δ_pos
  have hf (n : ℕ) : 0 < f n := by unfold f waveBudget; positivity
  have hmono : Monotone f := waveBudget_mono hq
    (pow_le_one₀ d.δ_pos.le d.δ_le) (inv_pos.mpr hR).le
  let G := C*f (d.N+J)*R₀
  have hG : 0 < G := mul_pos (mul_pos hc (hf _)) hR₀
  refine ⟨G,hG.le,?_⟩
  intro k ε c he hcell
  have hall : ∀ᶠ i : ℕ in atTop, ∀ n ∈ Finset.range (d.N+J), ∀ j ∈ Finset.range J,
      InteriorLift e S A J (2*(d.N+J)) k i n j L b c C G ε (f n) := by
    refine (eventually_all_finset _).mpr fun n hn =>
      (eventually_all_finset _).mpr fun j hj => ?_
    have hn' := Finset.mem_range.mp hn
    have hle : C*f n*R₀ ≤ G := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmono hn'.le) hc.le) hR₀.le
    filter_upwards [hlift k (2*n) j (hf n) hC hle he hcell (Finset.mem_range.mp hj)] with i hi
    intro h Y ξ a P r hs hg
    exact hi (by omega : 2*n < 2*(d.N+J)) hs hg
  filter_upwards [hall] with i hi
  exact fun n hn j hj => hi n (Finset.mem_range.mpr hn) j (Finset.mem_range.mpr hj)

end SarnakK.PrimeTransfer
