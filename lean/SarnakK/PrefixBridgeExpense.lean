module

public import SarnakK.PrefixBridgeBoxes
public import SarnakK.PrefixBridgeCount
public import SarnakK.PrefixBridgeAlign

/-!
# Total logarithmic dictionary cost on the actual boxes

The ideal bound pays for every path and the prefix period at once.
The constants for the public modulus, alignment and record are kept
independent of the numbers of cells and slots.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer Metric CellLaw Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "dK" => Module.finrank ℚ K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A₀ : BallSupply K} {L : UpperBox e Ω R U A₀}

def prefixExpense (C B : ℝ) : ℝ :=
  (C*B)*(2*(C*B)+1) + (2*B+1) + B

theorem prefixExpense_nonneg {C B : ℝ} (hc : 1 ≤ C) (hb : 1 ≤ B) :
    0 ≤ prefixExpense C B := by
  unfold prefixExpense
  positivity

theorem prefixExpense_ge {C B : ℝ} (hc : 1 ≤ C) (hb : 1 ≤ B) :
    B ≤ prefixExpense C B := by
  unfold prefixExpense
  exact le_add_of_nonneg_left (by positivity)

theorem prefixExpense_card {C B H : ℝ} (hc : 1 ≤ C) (hb : 1 ≤ B) (hh : 1 ≤ H) :
    C*B*H ≤ prefixExpense C B * H^2 := by
  have hn : 0 ≤ C*B := by positivity
  have h₁ : C*B ≤ (C*B)*(2*(C*B)+1) := le_mul_of_one_le_right hn (by linarith)
  have h₂ : H ≤ H^2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hh
  refine mul_le_mul ?_ h₂ (by linarith) (prefixExpense_nonneg hc hb)
  unfold prefixExpense
  exact (h₁.trans (le_add_of_nonneg_right (by positivity))).trans
    (le_add_of_nonneg_right (by positivity))

theorem prefixExpense_budget {C B H Z W q a l : ℝ}
    (hc : 1 ≤ C) (hb : 1 ≤ B) (hh : 1 ≤ H) (hz : 1 ≤ Z) (hw : 1 ≤ W)
    (hq : q ≤ (C*B)*(2*(C*B)+1) * (H*Real.log (2*H)))
    (ha : a ≤ (2*B+1) * Real.log (2*Z*H))
    (hl : l ≤ B*prefixRoom H Z W + q + (2*B+1)*Real.log (2*Z*H)) :
    q ≤ prefixExpense C B * prefixRoom H Z W ∧
    a ≤ prefixExpense C B * prefixRoom H Z W ∧
    l ≤ prefixExpense C B * prefixRoom H Z W := by
  have h₁ : 0 ≤ H*Real.log (2*H) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have h₂ : 0 ≤ Real.log (2*Z*H) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) hh)
  have h₃ : 0 ≤ Z/H^12 := by positivity
  have h₄ : 0 ≤ prefixRoom H Z W := by unfold prefixRoom; linarith only [hw,h₁,h₂,h₃]
  have h₅ : H*Real.log (2*H) ≤ prefixRoom H Z W := by
    unfold prefixRoom
    linarith only [hw,h₂,h₃]
  have h₆ : Real.log (2*Z*H) ≤ prefixRoom H Z W := by
    unfold prefixRoom
    linarith only [hw,h₁,h₃]
  have hx : q ≤ (C*B)*(2*(C*B)+1)*prefixRoom H Z W :=
    hq.trans (mul_le_mul_of_nonneg_left h₅ (by positivity))
  have hy := mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ 2*B+1)
  have hn : 0 ≤ (C*B)*(2*(C*B)+1)*prefixRoom H Z W := by positivity
  have ho : 0 ≤ (2*B+1)*prefixRoom H Z W := by positivity
  have hp : 0 ≤ B*prefixRoom H Z W := by positivity
  unfold prefixExpense
  constructor
  · linarith only [hx,ho,hp]
  constructor
  · linarith only [ha,hy,hn,hp]
  · linarith only [hl,hx,hy]

def prefixTotal (C D : ℝ) : ℝ :=
  let b := prefixExpense C D
  b + b*(b+b*b)

theorem prefixTotal_nonneg {C D : ℝ} (hc : 1 ≤ C) (hd : 1 ≤ D) :
    0 ≤ prefixTotal C D := by
  have h := prefixExpense_nonneg hc hd
  unfold prefixTotal
  dsimp only
  positivity

theorem prefix_log_side (e : Coordinates K) {D H Z : ℝ} {k : ℕ} (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hz : 1 ≤ Z) (hk : 0 < k)
    (h : (k : ℝ)^dK ≤ D*(Z*H)) :
    Real.log ((cube e k).card : ℝ) ≤ (2*D+1)*Real.log (2*Z*H) := by
  rw [card_cube,Nat.cast_pow,mul_assoc 2 Z H]
  exact prefix_log_cover (zero_lt_one.trans_le hd)
    (one_le_mul_of_one_le_of_one_le hz hh) (by positivity) h

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    {P : Labels J I → Ideal (𝓞 K)} {m : A → Ideal (𝓞 K)} {F : PrefixFrame P m}
    {B : (∀ s, J s) → PrefixAligned e} {N : ℕ}

variable [∀ t, Fintype (𝓞 K ⧸ P t)] [∀ t, Nontrivial (𝓞 K ⧸ P t)]
    [∀ s j, Nontrivial (I s j)] (X : PrefixBoxes L N F B)

set_option maxHeartbeats 1600000 in
theorem PrefixBoxes.expense {C D H W : ℝ} (h : PrefixIdealBound K C)
    (hc : 1 ≤ C) (hd : 1 ≤ D) (hh : 1 ≤ H) (hw : 1 ≤ W) (hm : Function.Injective m)
    (hn : ∀ u, (Ideal.absNorm (Ideal.span {F.d u}) : ℝ) ≤ D*H)
    (ht : ((tiles e (X.M+1)).card : ℝ) ≤ D)
    (hs : ∀ j, ((B j).H : ℝ)^dK ≤ D*((N : ℝ)^dK*H))
    (hb : ∀ j, (B j).cost ≤ D*prefixRoom H ((N : ℝ)^dK) W +
      Real.log (Ideal.absNorm (⨅ t, P t)) + (2*D+1)*Real.log (2*(N : ℝ)^dK*H)) :
    X.stage.cost ≤ prefixTotal C D * (H^2 * prefixRoom H ((N : ℝ)^dK) W) := by
  have hz : 1 ≤ (N : ℝ)^dK := one_le_pow₀ (by exact_mod_cast (show 1 ≤ N from X.positive))
  obtain ⟨hcard,hq⟩ := F.budget h hc hd hh hm hn
  have h' (j : ∀ s, J s) := prefixExpense_budget hc hd hh hz hw hq
    (prefix_log_side e hd hh hz (B j).pos (hs j)) (hb j)
  let j₀ := prefixTuple (Classical.choice F.hasPaths)
  exact (F.storage B X.nonneg).cost_bound hh (prefixExpense_nonneg hc hd)
    (prefixRoom_nonneg hh hz hw) (hcard.trans (prefixExpense_card hc hd hh)) (h' j₀).1
    (ht.trans (prefixExpense_ge hc hd)) (fun i => (h' (prefixTuple i)).2.1)
    (fun i => (h' (prefixTuple i)).2.2)

end SarnakK.OrdinaryLaw
