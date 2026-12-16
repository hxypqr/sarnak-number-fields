module

public import SarnakK.RowBridgeTilt
public import SarnakK.RowBridgeCut

/-!
# Joint concentration at a prescribed tolerance
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

open SarnakK.OrdinaryLaw SarnakK.CellLaw
open scoped NumberField

variable {K T : Type} [Field K] [NumberField K] [Fintype T]
variable {S : Type} [Fintype S] [DecidableEq S] {I : S → Type}
    [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (p : (Σ s, I s) → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]
    (P : T → Ideal (𝓞 K))

/-- The row weight before the remaining mark is at most R.
The ratios of ideal norms to label counts cost at most L. -/
structure RowCaps (M : ℝ) (N : ℕ) (R L ε : ℝ) where
  A : S → ℝ
  hA : ∀ s i, (Ideal.absNorm (p ⟨s,i⟩) : ℝ) ≤ A s
  hR : 0 ≤ R
  hL : 0 < L
  clip : (∏ s, (1 + A s / Fintype.card (I s))) ≤ ε * L
  rest : restBound (fun l => 𝓞 K ⧸ p l) A ≤ L
  ratio : ∀ i, (Fintype.card T : ℝ)⁻¹ * Ideal.absNorm (P i) ≤ L
  suffix : ∀ d, M * Ideal.absNorm (rowModulus p d) / N ≤ R
  top : ∀ i, M * Ideal.absNorm (P i) / N ≤ R

variable {p P} {C M R L ε c : ℝ} {N n H : ℕ} [∀ l, Nontrivial (𝓞 K ⧸ p l)]
    [∀ s, Nontrivial (I s)]

set_option maxHeartbeats 800000 in
theorem RowCaps.affordable
    (s : RowCaps p P M N R L ε)
    (hC : 1 ≤ C) (hc : PrefixIdealBound K C)
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hH : 0 < H) (hn : ∀ i, H^3 < Ideal.absNorm (p i))
    (hT : (Fintype.card T : ℝ)⁻¹ ≤ ε)
    (hε : 0 < ε) (h₈ : ε ≤ 1/8)
    (hM : 0 ≤ M) (hc₁ : 1 ≤ c) (hs : R*L*c ≤ ε^2)
    (hlog : Real.log (2 * (n : ℝ)) ≤ c) :
    ∃ a : RowScale p P M N, a.price n H ≤ 36000 * C * ε := by
  have hb := mul_nonneg s.hR s.hL.le
  let ht := smallTilt hε h₈ hc₁ hb hs
  have hf {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ R) (hy : y ≤ L) : x * y ≤ R * L :=
    (mul_le_mul_of_nonneg_left hy hx).trans (mul_le_mul_of_nonneg_right hx' s.hL.le)
  let a : RowScale p P M N := ⟨s.A, s.hA, L, ε, s.hL, hε.le, s.clip, ht, ht,
    fun d => hf (by positivity) (s.suffix d) s.rest,
    fun d i => hf (by positivity) (s.suffix d) (s.ratio i),
    fun i => hf (by positivity) (s.top i) le_rfl,
    fun i j => hf (by positivity) (s.top i) (s.ratio j)⟩
  refine ⟨a,?_⟩
  have hi := prefix_label_injective p hp
  have hsmall := (le_mul_of_one_le_right hb hc₁).trans hs
  have hsm : R*L ≤ ε := hsmall.trans (by nlinarith)
  have ht' : primeBudget n (R*L) (c/ε) 0 1 ≤ 33*ε := by
    simpa using primeBudget_tilt hε hc₁ hs hlog 0
  have hcost (b : Finset (Σ s, I s)) :
      flagBudget (fun i : {i // i ∉ b} => 𝓞 K ⧸ p i.val) n H (R*L) (c/ε) 1 ≤
        33*ε + 64 * C * ε := by
    refine (flagBudget_tail hC hc (fun i : {i // i ∉ b} => p i.val)
      (hi.comp Subtype.val_injective) n H hH (fun i => hn _) hb _).trans ?_
    exact add_le_add ht' (mul_le_mul_of_nonneg_left hsm (by positivity))
  have hsu : (𝔼 d, suffixPenalty (fun i => 𝓞 K ⧸ p i) d n H (R*L) (c/ε)) ≤
      33*ε + 64 * C * ε := by
    exact (Finset.expect_le_expect (s := Finset.univ)
      (fun d _ => hcost (rowKeep d))).trans_eq (Fintype.expect_const _)
  have hclip := hcost ∅
  have htop := primeBudget_tilt hε hc₁ hs hlog (Fintype.card T : ℝ)⁻¹
  unfold RowScale.price comparisonCost clipPenalty
  dsimp only [a,ht,smallTilt]
  have hge := le_mul_of_one_le_left hε.le hC
  linarith only [hsu,hclip,htop,ht',hT,hge,hε]

end SarnakK.RecordFit
