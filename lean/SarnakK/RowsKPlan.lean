module

public import SarnakK.RowsKSingle
public import SarnakK.MixedKProfile
public import SarnakK.RowsKTarget

/-!
# Synchronizing request prices with the remaining graph density
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
open Overlap OrdinaryLaw MarkGraph Filter Flatten
variable {Z P S : Finset (𝓞 K)} {E G H : Arcs Z P}

theorem start_cost {p m D : ℕ} {T₀ : ℝ} (_hd : 1 ≤ D)
    (hm : 0 < m) (hm' : m ≤ D^p) (ht : 1 ≤ T₀) (ht' : T₀ ≤ (D:ℝ)^p) :
    1 ≤ (m:ℝ)^2*T₀ ∧ (m:ℝ)^2*T₀ ≤ (D:ℝ)^(3*p) := by
  have h₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₂ : (m:ℝ) ≤ (D:ℝ)^p := by exact_mod_cast hm'
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁) ht,?_⟩
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ 2) ht'
    (zero_le_one.trans ht) (by positivity)).trans_eq ?_
  rw [← pow_mul,← pow_add]
  congr 1
  omega

theorem change_density {p q D : ℕ} {τ : ℝ} (ht : 0 < τ)
    (hd : 1 ≤ D) (hle : p ≤ q) (h : 1 ≤ τ*(D:ℝ)^p) : 1 ≤ τ*(D:ℝ)^q :=
  h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hd : 1 ≤ (D:ℝ)) hle) ht.le)

theorem row_size_limit {D i n : ℕ} {X : ℝ} (hx : 0 < X) (hn : 0 < n)
    (hpow : D^n ≤ 2^i) (hlog : (2^i:ℝ)^2 ≤ Real.log X) : (D:ℝ) ≤ X := by
  have hdi := (Nat.le_self_pow hn.ne' D).trans hpow
  have hd' : (D:ℝ) ≤ (2:ℝ)^i := by exact_mod_cast hdi
  have hl := (le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (by decide : 2 ≠ 0)).trans hlog
  linarith [Real.log_le_sub_one_of_pos hx]

theorem RowRelation.enlarge {e : Coordinates K} {r m : ℕ} {A : Stage e r}
    {S' : Finset (𝓞 K)} {D : ℝ} (h : RowRelation A S' m D) (hs : S' ⊆ S) :
    RowRelation A S m D := by
  obtain ⟨w,hw,hb,x,hx,he⟩ := h
  exact ⟨w,hw,hb,x,hs hx,he⟩

def stepPower (K : Type) [Field K] [NumberField K] (B s p : ℕ) (g : LiftBudget) :=
  coordScale s (terminalPower K g.modulus B s) g.loss p

def horizontalScales (K : Type) [Field K] [NumberField K] (cost : LiftRequest → LiftBudget)
    (B s : ℕ) (g : ℕ → ℕ) {r : ℕ} (i : Fin r) :=
  stepPower K B s (g i.val) (cost (rowRequest s (g i.val)))

theorem rowRadius_nonneg (e : Coordinates K) {L R : ℝ} (hl : 0 < L) (hr : 0 < R)
    (l : ℕ) : 0 ≤ rowRadius e L R l := by
  unfold rowRadius
  exact add_nonneg (by positivity) (le_max_of_le_right (sq_nonneg _))

end SarnakK.PrimeTransfer.ArchPeriod
