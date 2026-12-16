module

public import SarnakK.MixedKBack
public import SarnakK.PhaseKLifts
public import SarnakK.PhaseKCubeRoom
public import SarnakK.MarkWaveRepresentatives

/-!
# A uniform lifting request for the corrected model
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open SimLift OrdinaryLaw MarkGraph TwoStep Flatten

variable {e : Coordinates K} {r b s : ℕ} {Z P S : Finset (𝓞 K)} {G : Arcs Z P}
  {A : Stage e r} {B H D T : ℝ}
  {Q : 𝓞 K → (Fin (Module.finrank ℚ K) → ℝ) → Fin r → ℝ}
  {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}

open Filter

def mixedRequest (r s k p : ℕ) : LiftRequest := ⟨r,s+s,k,p⟩

def stageHeight (K : Type) [Field K] [NumberField K] (B s k : ℕ) (c : LiftBudget) :=
  max k (terminalPower K c.modulus B (s+s))

theorem grid_bound {N : ℕ} (hn : 1 ≤ (N:ℝ)) (hD : D ≤ N) (hB : B ≤ N) (s : ℕ) :
    gridWidth s (2*D+B+1) ≤ (9*(s:ℝ)+1)*N := by
  have hc : ⌈2*D+B+1⌉₊ ≤ 4*N := Nat.ceil_le.mpr (by push_cast; linarith)
  have hc' : (⌈2*D+B+1⌉₊:ℝ) ≤ 4*N := by exact_mod_cast hc
  have h' : 2*(⌈2*D+B+1⌉₊:ℝ)+1 ≤ 9*N := by linarith
  have hh := mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α:=ℝ) s)
  unfold gridWidth
  linarith

theorem grid_room (e : Coordinates K) (P : BallSupply K) {a b : ℕ}
    (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v) (s p : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D : ℕ},
      MarkedWindow a b B J₀ i u H X → i+1 ≤ D → D^(p+1) ≤ 2^i →
      ∀ {T : ℝ}, T ≤ (D:ℝ)^p →
      ∀ q ∈ P.T (2^u),
        ‖timeMul e q‖ * gridWidth s (2*(D:ℝ)^p+T+1) ≤ ((v*H:ℕ):ℝ) := by
  obtain ⟨C,hC,hm⟩ := MarkWave.multiplier_bound e
  have h₀ : ∀ᶠ D : ℕ in atTop, C*(9*(s:ℝ)+1) ≤ D :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [cube_room ha hb B J₀ v hv (p+1) zero_lt_one 1 _ h₀] with X hr
  intro i u H D hw hi hpow T ht q hq
  obtain ⟨hc,_,hd,_⟩ := hr hw hi hpow
  have hD : 1 ≤ (D:ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hh := grid_bound (N:=D^p) (by rw [Nat.cast_pow]; exact one_le_pow₀ hD)
    (by rw [Nat.cast_pow] : (D:ℝ)^p ≤ (D^p:ℕ)) (by rw [Nat.cast_pow]; exact ht : T ≤ (D^p:ℕ)) s
  rw [Nat.cast_pow] at hh
  refine (mul_le_mul (hm P _ _ hq) hh (gridWidth_pos ..).le (by positivity)).trans ?_
  calc
    _ = C*(9*(s:ℝ)+1) * (D:ℝ)^p * ((2^u:ℕ):ℝ) := by ring
    _ ≤ (D:ℝ)^(p+1) * ((2^u:ℕ):ℝ) := by rw [pow_succ']; gcongr
    _ ≤ (H:ℝ) := (le_div_iff₀ (by positivity)).mp hd
    _ ≤ ((v*H:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left H hv

theorem mixed_lift {E : Arcs Z P} {X τ : ℝ} {k p v D B₀ : ℕ}
    {cost : LiftBudget}
    (hl : LiftsOn e E X v D B₀ (mixedRequest r s k p) cost)
    (hX : 1 ≤ X) (hG : G ⊆ E) (hn : Network G S τ) (ht : 1 ≤ τ*(D:ℝ)^p)
    (hend : Ends G (fun x => x.val ∈ S))
    (hh : A.h = v) (hs : A.d = s) (hc : A.law.scale ≤ (D:ℝ)^p)
    (hm : Model A S z H) (hq : ∀ x ∈ S, ∀ i, IntFn A.d (fun t => Q x t i))
    (hheight : RowHeight A S b Q (X^k)) {W : EdgeBook e r Z P}
    (hbook : LocalBook W (rowStage A b Q) G T) (ht' : T ≤ (D:ℝ)^p) :
    ∃ z' : 𝓞 K → MvPolynomial J ℝ, Outcome (restrictStage (rowStage A b Q) S)
      W G S z' (X^k) T ((X/v)^dK) (X^stageHeight K B₀ s k cost) (D^cost.loss) := by
  have hx := zero_lt_one.trans_le hX
  obtain ⟨z',hm'⟩ := rowStage_model hm (by positivity) hq hheight
  have hd : A.d+A.d = s+s := by rw [hs]
  have h := hl hG hn ht (A:=restrictStage (rowStage A b Q) S) hh hd hc
    (restrictStage_model hm' Z) (restrictStage_book hbook hend) ht'
  refine ⟨restrictPoly z' S,?_⟩
  rcases h with h|⟨G',hG',hsym,S',hS',hvol,hvol',hh',m,hm₀,hm₁,R',hr,hr',hcoeff,hmo,hbo⟩
  · exact Or.inl h
  refine Or.inr ⟨G',hG',hsym,S',hS',hvol,hvol',hh',m,hm₀,hm₁,R',hr,hr',?_,hmo,hbo⟩
  exact fun x hx i hi => (hcoeff x hx i hi).trans
    (pow_le_pow_right₀ hX (le_max_right k _))

end SarnakK.PrimeTransfer.ArchPeriod
