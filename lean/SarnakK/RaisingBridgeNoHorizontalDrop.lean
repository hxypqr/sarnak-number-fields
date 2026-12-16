module

public import SarnakK.RaisingBridgeNoHorizontal
public import SarnakK.RaisingBridgeRegularDrop

/-!
# The marked problem reduces to windows excluding integer horizontal forms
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


def NoHorizontalReduction (A : BallSupply K) (e : Coordinates K) (a b : ℕ) : Prop :=
  ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L β c : ℝ, 1 < L → 0 < β → 0 < c → ∀ r s : ℕ,
    ∃ t q N M R : ℕ, s ≤ t ∧ 0 < q ∧ 0 < N ∧ 0 < M ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^N ≤ 2^i →
        NoHorizontalFamily e (markedSignal A P J u) L X H β c r s D t (D^q) →
        ArchWitness e (markedSignal A P J u) L X H β c (D^M) R ∨
        NilFamily e (markedSignal A P J u) L X H β c r M (D^M)


theorem NoHorizontalReduction.regular (h : NoHorizontalReduction A e a b)
    (ha : 0 < a) : RegularCommonReduction A e a b := by
  intro B hB J hJ L β c hL hβ hc r s
  obtain ⟨t,q,N,M,R,ht,hq,hN,hM,h⟩ := h B hB J hJ L β c hL hβ hc r s
  let m := HorizontalForm.Pivot.modelOrder r t
  have hq' : 2 ≤ q * lineExponent t := (by unfold lineExponent; omega :
    2 ≤ lineExponent t).trans (Nat.le_mul_of_pos_left _ hq)
  refine ⟨t,m,q*lineExponent t,N,M,R,ht,hq',hN,hM,?_⟩
  obtain ⟨n,hn⟩ := eventually_atTop.mp (KernelChart.threshold r t)
  filter_upwards [h,primary_eventually ha (eventually_ge_atTop n)] with X hred hi
  intro i u H hw hg P hp hm D hd hpow hf
  have hd' := Nat.le_self_pow hq.ne' D
  have hle : n ≤ D^q := (hi hw).trans ((Nat.le_succ i).trans (hd.trans hd'))
  exact hred hw hg P hp hm D hd hpow (hf.exclude ht hd' (hn _ hle)
    (by rw [pow_mul]))

theorem top_cells_of_no_horizontal {T : Finset Letter} (ht : IntegralLetters T)
    (d : Grades) (hA : ThinBall A)
    (h : ∀ a : ℕ, 0 < a → ∃ b : ℕ, 1 < b ∧ NoHorizontalReduction A e a b ∧
      ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J → ∀ L : ℝ, 1 < L → ∀ R : ℕ, ArchInput A a b B J L R) :
    TowerTopCells A e (weightedWaves e T d) := by
  refine top_cells_of_regular_common ht d hA ?_
  intro a ha
  obtain ⟨b,hb,hred,harch⟩ := h a ha
  exact ⟨b,hb,hred.regular ha,harch⟩

end SarnakK.PrimeTransfer
