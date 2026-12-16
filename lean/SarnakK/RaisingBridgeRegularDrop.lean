module

public import SarnakK.RaisingBridgeRegularCommon

/-!
# Reduction to a common group with no bounded horizontal relation

The permitted relation degree and the power governing its denominator
are chosen before passing to the large index limit. They do not depend
on the particular window or complexity.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open Hecke
variable {A : BallSupply K} {P : Finset (𝓞 K)} {a b B J i u H D R : ℕ}
    {L X β c : ℝ} {e : Coordinates K}

def RegularCommonReduction (A : BallSupply K) (e : Coordinates K) (a b : ℕ) : Prop :=
  ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L β c : ℝ, 1 < L → 0 < β → 0 < c → ∀ r s : ℕ,
    ∃ t m q N M R : ℕ, s ≤ t ∧ 2 ≤ q ∧ 0 < N ∧ 0 < M ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^N ≤ 2^i →
        RegularCommonFamily e (markedSignal A P J u) L X H β c r s D t m (D^q) →
        ArchWitness e (markedSignal A P J u) L X H β c (D^M) R ∨
        NilFamily e (markedSignal A P J u) L X H β c r M (D^M)

theorem RegularCommonReduction.common (h : RegularCommonReduction A e a b)
    (hA : ThinBall A) (ha : 0 < a) (hb : 1 < b) : CommonNilReduction A e a b := by
  intro B hB J hJ L β c hL hβ hc r s
  obtain ⟨t,m,q,N,M,R,ht,hq,hN,hM,h⟩ := h B hB J hJ L β c hL hβ hc r s
  let W := max M (q*freezeCost K m+kernelDegree t m)
  have hW : M ≤ W := le_max_left _ _
  refine ⟨N,W,R,hN,hM.trans_le hW,?_⟩
  filter_upwards [h,marked_horizontal_drop hA e ha hb hL hβ hc B J t,
    eventually_gt_atTop (0:ℝ),primary_eventually ha (eventually_ge_atTop 1)] with X ht' hh hx hidx
  intro i u H hw hgrid P hp hm D hd hpow hf
  have hi := hidx hw
  have hd' : 2 ≤ D := by omega
  have hD : 0 < D := by omega
  have hle : 2*D ≤ D^q := (Nat.mul_le_mul_right _ hd').trans
    (by rw [← pow_two]; exact Nat.pow_le_pow_right hD hq)
  rcases hf.horizontal_or_regular hx hD ht hle m with hbad|hgood
  · right
    have hk := hh hw P hp hm (hd.trans (Nat.le_self_pow (by omega : q ≠ 0) D)) le_rfl hbad
    have h₁ : kernelDegree t m ≤ W := (Nat.le_add_left _ _).trans (le_max_right _ _)
    have h₂ : (D^q)^freezeCost K m ≤ D^W := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hD ((Nat.le_add_right _ _).trans (le_max_right _ _))
    exact hk.mono hx.le le_rfl h₁ (by positivity) h₂
  rcases ht' hw hgrid P hp hm D hd hpow hgood with harch|hlow
  · exact Or.inl (harch.raise hx.le (Nat.cast_nonneg _) (by positivity)
      (Nat.pow_le_pow_right hD hW))
  exact Or.inr (hlow.mono hx.le le_rfl hW (by positivity) (Nat.pow_le_pow_right hD hW))

theorem top_cells_of_regular_common {T : Finset Letter} (ht : IntegralLetters T)
    (d : Grades) (hA : ThinBall A)
    (h : ∀ a : ℕ, 0 < a → ∃ b : ℕ, 1 < b ∧ RegularCommonReduction A e a b ∧
      ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
        ∀ L : ℝ, 1 < L → ∀ R : ℕ, ArchInput A a b B J L R) :
    TowerTopCells A e (weightedWaves e T d) := by
  refine top_cells_of_common_laws ht d hA ?_
  intro a ha
  obtain ⟨b,hb,hred,harch⟩ := h a ha
  exact ⟨b,hb,hred.common hA ha hb,harch⟩

end SarnakK.PrimeTransfer
