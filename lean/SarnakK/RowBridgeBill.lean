module

public import SarnakK.RowBridgeMark
public import SarnakK.RowBridgeDecode

/-!
# The two prime fitting errors on aligned blocks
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

variable {V J : Type} [Fintype V]
    {q m : Ideal (𝓞 K)} {T : Finset (𝓞 K)}
    [∀ i, Fintype (𝓞 K ⧸ principalRow T i)]

def timedBill {I : Type} (e : Coordinates K) {q : Ideal (𝓞 K)} (hq : q ≠ ⊥)
    (p : I → Ideal (𝓞 K)) [Fintype I] [∀ i, Fintype (𝓞 K ⧸ p i)]
    (hn : ∀ i, p i ≠ ⊥) (v : V → 𝓞 K) (W : (𝓞 K ⧸ q) → V → ℝ)
    (F : Y → V → I → ℝ) (target : Y → V → Set.Icc (-1 : ℝ) 1) (y : Y) : ℝ :=
  let b := readIdeal e q hq y.2
  let k := timedMarks e p hn v y
  4 * sites (W b) (fun x => doubleFit (k x) (F y x) (readWord (target y) x)) +
  2 * sites (W b) (fun x => fit (k x) (F y x) (readWord (target y) x))

def shiftedTarget (e : Coordinates K) (v : V → 𝓞 K)
    (t : Y → Set.Icc (-1 : ℝ) 1) (y : Y) (x : V) : Set.Icc (-1 : ℝ) 1 :=
  t (timedShift e (v x) y)

theorem common_sites (e : Coordinates K) (hq : q ≠ ⊥)
    (hn : ∀ i, principalRow T i ≠ ⊥) (hm : m ≠ ⊥) (a : 𝓞 K ⧸ m)
    (v : V → 𝓞 K) (E : V ≃ (𝓞 K ⧸ m)) (hv : ∀ i, Ideal.Quotient.mk m (v i) = E i)
    (W : (𝓞 K ⧸ q) → ℝ) (A : (𝓞 K ⧸ q) → J → V → ↥T → ℝ)
    (pick : Y → J) (t : Y → Set.Icc (-1 : ℝ) 1)
    {y : Y} (hy : readIdeal e m hm y.2 = a) :
    sites (publicWeights q v W (readIdeal e q hq y.2)) (fun x =>
      fit (timedMarks e (principalRow T) hn v y x) (fun _ => publicWords e hq A pick y x)
        (readWord (shiftedTarget e v t y) x)) =
    𝔼 x, markedError e T (sampledWeight e hq W)
      (alignWord e hm a v E (publicWords e hq A pick)) (fun z => (t z : ℝ))
      (timedShift e (v x) y) := by
  unfold sites
  refine Finset.expect_congr rfl fun x _ => ?_
  dsimp only
  rw [common_mark_fit,markedError,sampledWeight_shift,alignWord_shift e hm a v E hv _ hy,
    mul_assoc]
  <;> rfl

set_option maxHeartbeats 800000 in
theorem bill_identity (e : Coordinates K) (hq : q ≠ ⊥)
    (hn : ∀ i, principalRow T i ≠ ⊥) (hm : m ≠ ⊥) (a : 𝓞 K ⧸ m)
    (v : V → 𝓞 K) (E : V ≃ (𝓞 K ⧸ m)) (hv : ∀ i, Ideal.Quotient.mk m (v i) = E i)
    (W : (𝓞 K ⧸ q) → ℝ) (A : (𝓞 K ⧸ q) → J → V → ↥T → ℝ)
    (pick : Y → J) (F : Y → V → ↥T → ℝ) (t : Y → Set.Icc (-1 : ℝ) 1) :
    alignedRead e hm a (timedGap e hq (principalRow T) hn v (publicWeights q v W) A
      pick F (shiftedTarget e v t)) =
    fun y => alignedRead e hm a (fun z => 𝔼 x, markedError e T (sampledWeight e hq W)
      (alignWord e hm a v E (publicWords e hq A pick)) (fun u => (t u : ℝ))
      (timedShift e (v x) z)) y -
      alignedRead e hm a (timedBill e hq (principalRow T) hn v (publicWeights q v W)
        F (shiftedTarget e v t)) y := by
  funext y
  by_cases hy : readIdeal e m hm y.2 = a
  · simp only [alignedRead,ite_eq_left hy,← common_sites e hq hn hm a v E hv W A pick t hy]
    simp only [timedGap,fitGap,timedBill,publicWords]
    ring
  · simp only [alignedRead,ite_eq_right hy,mul_zero,sub_zero]

end SarnakK.OrdinaryLaw
