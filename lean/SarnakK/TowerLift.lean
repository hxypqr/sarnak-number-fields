module

public import SarnakK.TowerFinite
public import SarnakK.TowerRegion
public import SarnakK.MarkWaveTower
public import SarnakK.RaisingBridgeInterior

/-!
# Lifting at all levels below a bounded tower
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}


open Amplification

variable {B R L b : ℝ} {J : ℕ} {η : ℕ → ℝ} {d : ∀ m, Parameters J B R (η m)}

theorem upper_budget_rate (hd : ControlledParameters d) {C : ℝ} :
    RealTowerBound (fun m => waveBudget C ((d m).δ^2) R⁻¹ ((d m).N+J)) := by
  have hu := RealTowerBound.const (1+C^2)
  have hv := hd.square.inv_quotient (.const 3) (fun _ => by norm_num)
  have hw := (hu.div hv (fun i => by positivity)).variable_pow (fun i => by positivity)
    (hd.depth.add (.const J))
  exact (RealTowerBound.const R⁻¹).mul hw (fun i => by positivity)

set_option maxHeartbeats 3000000 in
theorem CutModel.interior_rate (model : CutModel e S) (apx : TowerCellCutApproximation A e S)
    (hL : 1 < L) (hb : 0 < b) (hR : 0 < R) (hd : ControlledParameters d) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      ∃ G : ℕ → ℝ, (∀ m, 0 ≤ G m) ∧ RealTowerBound G ∧
      ∀ {k : ℕ → ℕ} {ε c : ℕ → ℝ}, TowerBound k → (∀ m, 0 < ε m) → (∀ m, 0 < c m) →
        RealTowerBound (fun m => (ε m)⁻¹) → RealTowerBound (fun m => (c m)⁻¹) →
        TowerEventually (fun m i => ∀ n < (d m).N+J, ∀ j < J,
          InteriorLift e S A J (2*((d m).N+J)) (k m) i n j L b (c m) C (G m) (ε m)
            (waveBudget C ((d m).δ^2) R⁻¹ n)) := by
  obtain ⟨C₀,R₀,hC₀,hR₀,hlift⟩ := model.region_raise_rate A (tower_ambient hL J) hb
  refine ⟨C₀,hC₀,?_⟩
  intro C hC
  have hc := zero_lt_one.trans_le (hC₀.trans hC)
  let N (m) := (d m).N+J
  have hN : TowerBound N := hd.depth.add (.const J)
  let f (m) := waveBudget C ((d m).δ^2) R⁻¹
  have hf (m n : ℕ) : 0 < f m n := by
    have := (d m).δ_pos
    unfold f waveBudget
    positivity
  have hmono (m) : Monotone (f m) := waveBudget_mono (sq_pos_of_pos (d m).δ_pos)
    (pow_le_one₀ (d m).δ_pos.le (d m).δ_le) (inv_pos.mpr hR).le
  let G (m : ℕ) := C*f m (N m)*R₀
  have hG (m) : 0 < G m := mul_pos (mul_pos hc (hf m _)) hR₀
  have hF : RealTowerBound (fun m => f m (N m)) := upper_budget_rate hd
  have hG' : RealTowerBound G := ((RealTowerBound.const C).mul hF
      (fun m => (hf m _).le)).mul (.const R₀) (fun _ => hR₀.le)
  refine ⟨G,fun m => (hG m).le,hG',?_⟩
  intro k ε c hk he hcell he' hcell'
  suffices H : TowerEventually (fun m i => ∀ n ≤ N m, n < N m → ∀ j < J,
      InteriorLift e S A J (2*N m) (k m) i n j L b (c m) C (G m) (ε m) (f m n)) from
    H.mono fun m i hi n hn => hi n hn.le hn
  apply TowerEventually.below
  intro n hn
  have hf' : RealTowerBound (fun m => f m (n m)) := hF.mono fun m => hmono m (hn m)
  have hle (m) : C*f m (n m)*R₀ ≤ G m := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hmono m (hn m)) hc.le) hR₀.le
  obtain ⟨t,ht,ht',hr⟩ := hlift (fun m => hf m (n m))
    (fun m => mul_le_mul_of_nonneg_right hC (hf m (n m)).le) hle he hcell
    (show 0 ≤ (J:ℝ)+1 by positivity) hf'
    ((RealTowerBound.const C).mul hf' (fun m => (hf m _).le)) he' hcell'
  let l (m) := towerCuts K (k m) (2*n m)
  have hl : TowerBound l :=
    hk.add (((TowerBound.const 2).mul (hN.mono hn)).mul (.const _))
  obtain ⟨T,hT,hcut⟩ := apx (fun m => l m+2*dK) J (hl.add (.const _))
    (fun m => Nat.le_add_left _ _) c t hcell ht hcell' ht'
  obtain ⟨U,hU,hreg⟩ := hr l hl
  refine ⟨_,hT.maximum hU,?_⟩
  intro m i hi hn' j hj h Y ξ a P r hs hg hprof hp hshape X hX
  have hpush (p : 𝓞 K) (hmem : p ∈ P) (x : 𝓞 K)
      (hx : onMesh e (towerSites r J L a Y (2*n m) j) (towerSide i h j) x) :
      onMesh e (towerSites r J L a Y (2*n m+1) (j+1)) (2^i*towerSide i h j) (p*x) := by
    rw [← towerSide_succ]
    exact hg.push hprof (by omega) hj hs.side_positive (hshape p hmem) hx
  have hfit := hcut m i ((le_max_left _ _).trans hi) j hj.le hp hs.dyadic hs.lower hs.upper
  rw [towerSide_succ] at hfit
  rw [towerAtoms,towerSide_succ,towerCuts_succ]
  have hlog := (hs.tower_log j).trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr hj.le) 1) (by positivity))
  exact hreg m i ((le_max_right _ _).trans hi) (hs.tower_dyadic j) (hs.tower_lower j)
    hlog hs.large hp (hg.filled hprof (2*n m) (by omega) j hj.le)
    (hg.filled hprof (2*n m+1) (by omega) (j+1) hj) hpush hfit X hX

end SarnakK.PrimeTransfer
