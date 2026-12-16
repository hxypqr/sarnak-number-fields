module

public import SarnakK.SignBridgeMaximum
public import SarnakK.TraceLoss

/-!
# The maximal weighted pairing is continuous on the compact state

All test classes are closed for the pointwise topology before taking
the maximum. The time coordinate of the sampled law does not affect
the weight, so compactness of the full time space is unnecessary.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "Z" => CompactOrbit K
local notation "Test" => (𝓞 K → ℂ)
variable (e : Coordinates K) (T : Finset (𝓞 K)) (P : ℕ)

theorem continuous_traceWeight : Continuous (traceWeight e T) := by
  have hd : Continuous (timedData K) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  unfold traceWeight
  simp only [Fintype.expect_eq_sum_div_card]
  refine Continuous.div_const (continuous_finsetSum _ fun p _ => ?_) _
  exact continuous_const.mul ((continuous_markBase e p.val).comp hd)

def traceProfile (z : Z) (φ : Test) : ℝ := traceTest e T P φ (0,z)

theorem traceProfile_eq (y : Y) (φ : Test) :
    traceTest e T P φ y = traceProfile e T P y.2 φ := by
  have hw (x : 𝓞 K) : traceWeight e T (timedShift e x y) =
      traceWeight e T (timedShift e x (0,y.2)) := by
    unfold traceWeight
    refine Finset.expect_congr rfl fun p _ => ?_
    by_cases hp : p.val ≠ 0
    · rw [markBase_timedData e p.val hp,markBase_timedData e p.val hp]
      rfl
    · simp only [markBase,dite_eq_right hp]
  unfold traceProfile traceTest
  simp only [hw,timedSign]

theorem continuous_traceProfile :
    Continuous (fun u : Z × Test => traceProfile e T P u.1 u.2) := by
  unfold traceProfile traceTest
  simp only [Finset.expect_eq_sum_div_card]
  refine Continuous.norm (Continuous.div_const (continuous_finsetSum _ fun x _ => ?_) _)
  have hw : Continuous (fun u : Z × Test => traceWeight e T (timedShift e x (0,u.1))) :=
    (continuous_traceWeight e T).comp ((continuous_timedShift e x).comp
      (continuous_const.prodMk continuous_fst))
  have hs : Continuous (fun u : Z × Test => timedSign (x : K) (0,u.1)) :=
    (continuous_readSign (x : K)).comp continuous_fst
  exact (Complex.continuous_ofReal.comp hw).mul
    ((Complex.continuous_ofReal.comp hs).mul ((continuous_apply x).comp continuous_snd))

private theorem continuous_fix_left {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B → ℝ) (hf : Continuous (fun u : A × B => f u.1 u.2)) (a : A) :
    Continuous (f a) := by
  have h : Continuous (fun b : B => (a,b)) := continuous_const.prodMk continuous_id
  exact hf.comp h

theorem continuous_traceProfile_test (z : Z) : Continuous (traceProfile e T P z) :=
  continuous_fix_left (traceProfile e T P) (continuous_traceProfile e T P) z

def traceMaximum (S : Set (𝓞 K → ℂ)) (hc : IsCompact (closure S)) :
    (TimedOrbit K) →ᵇ ℝ :=
  let f : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => sSup (traceProfile e T P z '' closure S),
      hc.continuous_sSup (f := traceProfile e T P) (continuous_traceProfile e T P)⟩
  f.compContinuous ⟨Prod.snd,continuous_snd⟩

theorem traceMaximum_dominates (S : Set (𝓞 K → ℂ)) (hc : IsCompact (closure S))
    (y : Y) {φ : Test} (hφ : φ ∈ S) :
    traceTest e T P φ y ≤ traceMaximum e T P S hc y := by
  rw [traceProfile_eq]
  exact le_csSup (hc.bddAbove_image (continuous_traceProfile_test e T P y.2).continuousOn)
    (Set.mem_image_of_mem _ (subset_closure hφ))

theorem traceMaximum_nonneg (S : Set (𝓞 K → ℂ)) (hc : IsCompact (closure S))
    (hs : S.Nonempty) (y : Y) :
    0 ≤ traceMaximum e T P S hc y := by
  obtain ⟨φ,hφ⟩ := hs
  exact le_trans (show 0 ≤ traceTest e T P φ y from norm_nonneg _)
    (traceMaximum_dominates e T P S hc y hφ)

end SarnakK.OrdinaryLaw
