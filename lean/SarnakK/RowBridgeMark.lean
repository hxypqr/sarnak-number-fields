module

public import SarnakK.RowBridgeEnvelope
public import SarnakK.TraceWeight

/-!
# From hypothetical hits to the intrinsic one-point mark
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory RecordFit
open scoped Classical BigOperators BoundedContinuousFunction

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K

variable (e : Coordinates K) {V : Type} (T : Finset (𝓞 K))
    [∀ i, Fintype (𝓞 K ⧸ principalRow T i)]
    (hn : ∀ i, principalRow T i ≠ ⊥) (v : V → 𝓞 K)

theorem principal_timedMarks (y : Y) (x : V) :
    (𝔼 i, timedMarks e (principalRow T) hn v y x i) =
      traceWeight e T (timedShift e (v x) y) := by
  unfold traceWeight
  refine Finset.expect_congr rfl fun i _ => ?_
  have hi : i.val ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr (hn i)
  rw [timedMarks_eq,markBase_timedData e _ hi]
  unfold dividesState principalRow
  rw [mul_ite,mul_one,mul_zero]

theorem common_mark_fit (y : Y) (x : V) (f t : ℝ) :
    fit (timedMarks e (principalRow T) hn v y x) (fun _ => f) t =
      traceWeight e T (timedShift e (v x) y) * (f - t)^2 := by
  rw [fit,← Finset.expect_mul,principal_timedMarks]

variable {q : Ideal (𝓞 K)} {J : Type}

def publicWeights (q : Ideal (𝓞 K)) (v : V → 𝓞 K) (W : (𝓞 K ⧸ q) → ℝ)
    (b : 𝓞 K ⧸ q) (x : V) : ℝ := W (b + Ideal.Quotient.mk q (v x))

def publicWords (e : Coordinates K) {q : Ideal (𝓞 K)} (hq : q ≠ ⊥)
    {T : Finset (𝓞 K)} (A : (𝓞 K ⧸ q) → J → V → ↥T → ℝ) (pick : Y → J)
    (y : Y) (x : V) : ℝ :=
  common (A (readIdeal e q hq y.2) (pick y) x)

def markedError (e : Coordinates K) (T : Finset (𝓞 K)) (W C t : Y → ℝ) (y : Y) : ℝ :=
  W y * traceWeight e T y * (C y - t y)^2

def sampledWeight (e : Coordinates K) {q : Ideal (𝓞 K)} (hq : q ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) (y : Y) : ℝ := W (readIdeal e q hq y.2)

theorem sampledWeight_shift (hq : q ≠ ⊥) (W : (𝓞 K ⧸ q) → ℝ) (y : Y) (x : V) :
    sampledWeight e hq W (timedShift e (v x) y) =
      publicWeights q v W (readIdeal e q hq y.2) x :=
  congrArg W (readIdeal_shiftState e q hq (v x) y.2)

end SarnakK.OrdinaryLaw
