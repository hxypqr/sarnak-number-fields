module

public import SarnakK.PrefixBridgeChecked
public import SarnakK.PrefixBridgeModulus
public import SarnakK.RowBridgeReady

/-!
# A prefix stage from two entropy rates, with no dictionary or concentration hypothesis
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

open Hecke PrimeTransfer Frequency

theorem EntropySlots.has_tuple {K : Type} [Field K] (S : EntropySlots K) :
    Nonempty S.Tuple := by
  by_contra! he
  have h := S.law.1
  simp at h

attribute [local instance] EntropyBands.box

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {P : BallSupply K} {B : Type} [Fintype B] {r : B → Ideal (𝓞 K)}
    {n : ℕ} (H : EntropySchedule e R U n) (L : UpperBox e Ω R U P)
local notation "dK" => Module.finrank ℚ K


set_option maxHeartbeats 15000000 in
theorem EntropySchedule.produce_rate_stage (hR : Tendsto R (U : Filter ℕ) atTop)
    {A : EntropyState e R U} (h0 : H.history 0 = EntropyHistory.start A)
    {E : ℝ} (h : ∃ g : EntropyWord A, g.error ≤ E) (m : ℕ) (hm : m ≤ n)
    (C : EntropyLayout (EntropyHistory.start A) (H.history m))
    (D : EntropyLayout (H.history m) (H.history n))
    (F : PrefixFrame C.slots.ideals r) (hC : C.Resolves)
    (hq : F.c ≤ A.q) (hw : ∀ x, F.W (Ideal.Quotient.mk F.c x) = A.value x)
    {ξ ζ : ℝ} (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ)
    (lo : ∀ i, EntropySlice ((H.history m).state i) ξ)
    (up : ∀ i, EntropySlice ((H.history n).state i) ζ)
    (Y : EntropyBands K D.slots.Tuple)
    (hc : ∀ j i, IsCoprime ((lo j).state.q) (D.slots.ideals i))
    (ht : ∀ j (i : ↥Y.pool), IsCoprime ((lo j).state.q) i.val)
    (hp : Pairwise (fun i j => IsCoprime (D.slots.ideals i) (D.slots.ideals j)))
    (hsmall : ∑ s, (D.slots.v s)⁻¹ ≤ 1/12)
    {d : ℝ} (hd : ∀ i : ↥Y.pool, bandAtom D.slots.prob Y.label i * Ideal.absNorm i.val ≤ d)
    (N : D.slots.Tuple → ℕ) (k : C.slots.Tuple → ℕ) (side : C.slots.Tuple → D.slots.Tuple → ℕ)
    (hT : ∀ b, Y.T b = P.T (N b))
    {M c t H₀ ε M₁ : ℝ} {J : ℕ} (A' : RowAnalysis e)
    (hN : ∀ b, RowBounds A' P (N b) M₁)
    (hGeometry : ∀ b, 1 ≤ finalWordBound M₁ J ((N b : ℝ)^dK) →
      EntropyGeometry L C.slots F (N b) k (fun j => side j b) M c t H₀
        (finalWordBound M₁ J ((N b : ℝ)^dK)) ε)
    (hCount : 5 ≤ Fintype.card D.slots.S)
    (hPrime : ∀ i, (D.slots.ideals i).IsPrime)
    (hCut : ∀ i, (J : ℝ)^3 < Ideal.absNorm (D.slots.ideals i))
    (hSep : ∀ b, (J : ℝ)^3 ≤ (N b : ℝ)^dK / 2)
    (hRound : ∀ b, (N b : ℝ)^dK ≤ D.slots.spanSize b ∧
      D.slots.spanSize b ≤ 4/3 * (N b : ℝ)^dK)
    (hUpper : ∀ b : D.slots.Tuple, ∀ z : ∀ s, D.slots.I s (b s),
      (∏ s, (Ideal.absNorm (D.slots.p s (b s) (z s)) : ℝ)) ≤ 3/2 * D.slots.spanSize b)
    (hRatio : ∀ b, D.slots.penalty b ≤ M₁)
    {a w g f : ℝ}
    (hLo : ∀ i, ((H.history m).state i).Rate a g)
    (hUp : ∀ i, ((H.history n).state i).Rate w f)
    (hMod : ξ * M₁^6 ≤ Real.exp g) (hLast : ζ * M₁^3 * (J : ℝ)^6 ≤ Real.exp f)
    (hLarge : M₁^2 ≤ H₀) (hHeight : H₀ ≤ J) (hH : 2 ≤ H₀)
    (hgen : ∀ l, ∃ x : 𝓞 K, Ideal.span {x} = D.slots.ideals l)
    (hseed : PrefixSmooth F.c (H₀^3)) (hbase : t * H₀ ≤ H₀^3)
    (h2 : (2 : ℝ)^dK ≤ H₀^3)
    (ht₀ : 2 * (dK : ℝ) * Real.log 4 ≤ t)
    (hcost : Real.log (Ideal.absNorm F.c) ≤ t * (H₀ * Real.log (2*H₀)))
    (X : C.slots.Tuple → ℝ) (q : C.slots.Tuple → ℕ)
    (hx : ∀ j, 1 ≤ X j)
    (hlow : ∀ j, (q j : ℝ)^dK ∈ Set.Icc (X j) (2^dK * X j))
    (hside : ∀ j b, ((2^(side j b) : ℕ) : ℝ)^dK ∈
      Set.Icc ((N b : ℝ)^dK * X j) (2^dK * ((N b : ℝ)^dK * X j)))
    (hSize : ∀ j, lowerSiteCount e (q j) ≤ J)
    (hk : ∀ j, 0 < k j)
    (hlo : ∀ j, (lo (C.baseIndex j)).inner = L.prefixWindow hR
      (Nat.mul_pos (prefixPadding_pos e) (hk j))
      (prefix_centre_nonempty e ((prefixPadding e : ℝ)*q j)))
    (hup : ∀ j b, (up (D.suffix.join (C.baseIndex j,D.index b))).inner =
      L.prefixWindow hR
        (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) (hN b).positive) (hk j))
        (s := cube e (2^(side j b))) (by rw [← Finset.card_pos,card_cube]; positivity))
    (hError : mixedCost (prefixRowPrice dK (prefixPadding e)) (12 * ∑ s, (D.slots.v s)⁻¹) d
      (ζ * (H.bound (Real.sqrt E) n)^2) (ξ * (H.bound (Real.sqrt E) m)^2) +
        (456 * M₁⁻¹ + 36000 * A'.C * M₁⁻¹) ≤ ε) :
    ∃ b, ∃ Z : PrefixStage L (N b),
      1 ≤ finalWordBound M₁ J ((N b : ℝ)^dK) ∧
      Real.log (N b) / H₀ ≤ M₁⁻¹ ∧
      (H₀^5 * finalWordBound M₁ J ((N b : ℝ)^dK)) * Real.log (N b) / (N b : ℝ)^dK ≤ M₁⁻¹ ∧
      Z.Control c t H₀ (finalWordBound M₁ J ((N b : ℝ)^dK)) ε := by
  let W := fun b => finalWordBound M₁ J ((N b : ℝ)^dK)
  let pack (j : C.slots.Tuple) (b : D.slots.Tuple) :=
    Classical.choice ((hN b).check (lo (C.baseIndex j)) (up (D.suffix.join (C.baseIndex j,D.index b)))
      L D.slots b hR (Nat.mul_pos (prefixPadding_pos e) (hk j))
      (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) (hN b).positive) (hk j)) (by positivity)
      (hx j) (hlow j).1 (hlow j).2 (hside j b).1 (hside j b).2 (hlo j) (hup j b)
      (hSize j) (hSep b) (hLo _) (hUp _) hζ hMod hLast (hT b) hCount
      (fun i => hPrime (chooseLabel b i))
      (fun i => by exact_mod_cast hCut (chooseLabel b i))
      (D.slots.prefix_rowModulus hp b (N b) (hRound b) (hUpper b)) (hRatio b))
  let j₀ := Classical.choice C.slots.has_tuple
  have hW (b : D.slots.Tuple) : 1 ≤ W b := (le_max_left _ _).trans (pack j₀ b).alphabet
  have hM : 8 ≤ M₁ := (hN (Classical.choice D.slots.has_tuple)).slow
  obtain ⟨b,Z,hZ⟩ := H.produce_checked_stage L hR h0 h m hm C D F hC hq hw hξ hζ lo up Y hc ht
    hp hsmall hd N k side hT (W := W) (fun b => hGeometry b (hW b)) A'
    (σ := M₁⁻¹) (by positivity) (fun j b => (pack j b).checks)
    (fun j b => (pack j b).low) (fun j b => (pack j b).high)
    (fun j b => hHeight.trans_eq (by rw [(pack j b).height])) hH hgen hseed hbase h2 ht₀ hcost
    (fun j b => (le_max_right _ _).trans (pack j b).alphabet)
    X q hx hlow hside hk hlo hup hError
  have hN₁ : 1 ≤ (N b : ℝ) := by exact_mod_cast (hN b).positive
  have hY := Real.log_nonneg hN₁
  have h₁ : 0 < H₀ := by linarith only [hH]
  have h₂ := hW b
  refine ⟨b,Z,h₂,?_,?_,hZ⟩
  · rw [← one_div,div_le_div_iff₀ h₁ (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right (hN b).log (by positivity)).trans ((sq _).ge.trans hLarge)
  · refine le_trans ?_ (pack j₀ b).expense
    change H₀^5 * W b * _ / _ ≤ (J : ℝ)^5 * W b * _ / _
    gcongr

end SarnakK.OrdinaryLaw
