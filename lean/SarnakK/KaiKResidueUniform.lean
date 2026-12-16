module

public import SarnakK.KaiKResidueRamp
public import SarnakK.CharBridgeFamilyProfile
public import SarnakK.FixedPrime

/-!
# Uniform costs over families of moving smooth walls
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw Hecke MeasureTheory ColourMatrix Frequency
open scoped Classical BigOperators ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
local notation "V" => mixedEmbedding.mixedSpace K

theorem profile_mono {W : C(V,ℂ)} {hW : HasCompactSupport W} {C L L' : ℝ}
    (h : PrimeProfile W hW C L) (hle : L ≤ L') : PrimeProfile W hW C L' :=
  fun τ hτ => ⟨((h τ hτ).1).mono hle,((h τ hτ).2).mono hle⟩

namespace Walls

def Inside (w : Walls K) (S : Set V) := ∀ z, w.weight z ≠ 0 → z ∈ S

theorem compact {S : Set V} {w : Walls K} (h : w.Inside S) (hS : IsCompact S) :
    HasCompactSupport w.weight :=
  hS.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
    (fun z hz => h z hz) hS.isClosed)

def empty (K : Type) [Field K] [NumberField K] : Walls K := ⟨0,0,0,0⟩

theorem empty_bounded {M : ℝ} (hm : 0 ≤ M) : (empty K).Bounded M := by
  simp [empty,Bounded,hm]

theorem empty_inside (S : Set V) : (empty K).Inside S := by
  intro z hz
  rw [weight_ne] at hz
  refine (hz (Finset.prod_eq_zero (Finset.mem_univ
    (⟨0,Module.finrank_pos⟩ : Fin (Module.finrank ℚ K))) ?_)).elim
  simp [empty,wall,Real.smoothTransition.zero_of_nonpos le_rfl]

set_option maxHeartbeats 1400000 in
theorem uniform {C r Y : ℝ} (hC : 1 ≤ C) (hr : 0 < r)
    {S : Set V} (hS : IsCompact S) (hs : ∀ z ∈ S, mixedEmbedding.norm z ∈ Set.Icc r Y)
    (p : ℕ) :
    ∃ m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ w : Walls K, w.Bounded (((n:ℝ)+1)^p) →
      ∀ h : w.Inside S, PrimeProfile w.weight (compact h hS) C (((n:ℝ)+1)^m) := by
  let bad (n m : ℕ) (w : Walls K) :=
    ∃ h : w.Inside S, ¬PrimeProfile w.weight (compact h hS) C (((n:ℝ)+1)^m)
  let P (n m : ℕ) := ∃ w : Walls K, w.Bounded (((n:ℝ)+1)^p) ∧ bad n m w
  have choose_w (n : ℕ) : ∃ w : Walls K, w.Bounded (((n:ℝ)+1)^p) ∧ w.Inside S ∧
      ∀ m ≤ n, P n m → bad n (Nat.findGreatest (P n) n) w := by
    by_cases h : ∃ m ≤ n, P n m
    · obtain ⟨m,hm,h⟩ := h
      obtain ⟨w,hw,hb⟩ := Nat.findGreatest_spec (P := P n) hm h
      exact ⟨w,hw,hb.choose,fun _ _ _ => hb⟩
    exact ⟨empty K,empty_bounded (by positivity),empty_inside S,fun m hm h' =>
      (h ⟨m,hm,h'⟩).elim⟩
  choose w hw hi hb using choose_w
  have hf : ProfileFamily (fun n => (w n).weight) S :=
    ⟨scales w p hw,hS,fun z hz => (hr.trans_le (hs z hz).1).ne',hi⟩
  obtain ⟨L,hL,m,hl⟩ := hf.profile hC hr hs
  refine ⟨m+1,?_⟩
  filter_upwards [eventually_ge_atTop (m+1),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop L)] with n hn hnl z hz hzi
  by_contra hh
  have hp : P n (m+1) := ⟨z,hz,hzi,hh⟩
  obtain ⟨h₁,h₂⟩ := hb n (m+1) hn hp
  refine h₂ (profile_mono (hl n) ?_)
  refine le_trans ?_ (pow_le_pow_right₀ (by simp : 1 ≤ (n:ℝ)+1)
    (Nat.le_findGreatest (P := P n) hn hp))
  rw [pow_succ',mul_comm L,mul_comm ((n:ℝ)+1)]
  exact mul_le_mul_of_nonneg_left (hnl.trans (le_add_of_nonneg_right zero_le_one)) (by positivity)

end Walls

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
