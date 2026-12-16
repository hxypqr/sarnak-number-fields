module

public import SarnakK.MixedKFinal
public import SarnakK.PhaseKRowError

/-!
# The two-step obstruction gives a forbidden relation on an original window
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

open MarkGraph OrdinaryLaw Filter Flatten
open scoped ContDiff


open HorizontalRows Malcev

def rowPower (r t l : ℕ) := relationPower r t l + t + 1

theorem row_price {D q i t r : ℕ} (hd : r+dK+1 ≤ D) (hq : i+t+1 ≤ q) :
    (r:ℝ)*(D:ℝ)^i*((D^t:ℕ):ℝ) + Fintype.card J*(D:ℝ)^i*((D^t:ℕ):ℝ)+1 ≤
      ((D^q:ℕ):ℝ) := by
  have h : 1 ≤ (D:ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have h' : (r:ℝ)+dK+1 ≤ D := by exact_mod_cast hd
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_pow]
  apply le_trans _ (pow_le_pow_right₀ h hq)
  have hp := one_le_pow₀ h (n:=i+t)
  have hm := mul_le_mul_of_nonneg_right h' (zero_le_one.trans hp)
  rw [pow_succ,pow_add]
  rw [pow_add] at hm hp
  linarith

/-- The rows on a single vertex may have unbounded constant and integral
parts. Only the shared denominator, the residual errors and the local
logarithmic coordinates have to be small. -/
def MixedEvidence {Z P : Finset (𝓞 K)} (E : Arcs Z P)
    (X T Y : ℝ) (D r k t l : ℕ) (W : Fin r → J → ℝ) : Prop :=
  ∃ G ⊆ E, ((D:ℝ)^t)⁻¹*Y*(P.card:ℝ)^2 ≤ (G.card:ℝ) ∧
    ∃ (law : SkewLaw r) (g : ↥Z → (J → ℝ) → (Fin r → ℝ) × ℝ),
      ‖W‖ ≤ X^k ∧ law.B ≠ 0 ∧ law.scale ≤ (D:ℝ)^t ∧
      Compared G law W g (logDisplacement T) ((D:ℝ)^t) ∧
      (∀ x, ContDiff ℝ ∞ (g x)) ∧
      let Q := fun x => hessianJet (corrected law W (g x))
      Matches G (logDisplacement T) Q l ((D:ℝ)^t) ∧
      Ends G (fun x => Level (Q x) (l+1) ((D:ℝ)^t) ((D:ℝ)^t))

set_option maxHeartbeats 1800000 in
theorem horizontal_window (R : ArchPeriod K) (A : BallSupply K)
    {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L R₀ C α γ d M₀ : ℝ} (hL : 0 < L) (hr : 0 < R₀) (hc : 0 < C)
    (hα : 0 < α) (hγ : 0 < γ) (hd : 0 < d) (hM₀ : 0 < M₀)
    (r k t l : ℕ) (ht : 0 < t) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D j : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^(mixedPower t l*100) ≤ 2^i → 8+12*r+k+12 ≤ j →
      let h := v*H
      let T := X/(h:ℝ)
      let Y := T^dK
      ∀ {Z : Finset (𝓞 K)} {E : Arcs Z (A.T (2^u))} {f : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {θ : ℝ},
      Rich Z (A.T (2^u)) E f h (2^u) N L X R₀ C θ → 0 < (A.T (2^u)).card →
      R.JointPackets E (α*Y) M₀ (γ*Y) (primeError (2^u)) X (d*X/h) j →

      ∀ {p : Presentation} {M : Realization p} {W : Fin r → J → ℝ}
        {s q m : ℕ} (g : (J → ℝ) → M.G) (S : Set (J → ℝ)),
      rowPower r t l ≤ q → 0 < m → m ≤ D^t →
      MixedEvidence E X T (α*Y) D r k t l W →
      ∀ rows : HorizontalRows.System M r s (D^t), Approximation rows W g S m →
      ∃ f : HorizontalForm M s (D^q), ∃ a : ℕ, 0 < a ∧ a ≤ D^q ∧
        Horizontal.Relation s (fun y => f.value (g y)) S a (D^q:ℕ) := by
  have he := eventually_indices ha hb B J₀ (eventually_ge_atTop 0) (eventually_ge_atTop 0)
    (eventually_ge_atTop (r+dK+1))
  filter_upwards [he,central_window R A ha hb B J₀ v hv hL hr hc hα hγ hd hM₀ r k t l ht]
    with X hidx hx
  intro i u H D j hw hi hpow hj h T Y Z E f N θ rich hcard packet p M W s q m g S
    hq hm hm' hcomp rows happ
  obtain ⟨G,hG,hden,law,g',hW,hlaw,hs,hc',hg,hmatch,hlast⟩ := hcomp
  obtain ⟨w,hw₀,hk,hsmall⟩ :=
    hx hw hi hpow hj rich hcard packet hG hden W law g' hW hlaw hs hc' hg hmatch hlast
  obtain ⟨f₀,hr'⟩ := happ.horizontal hw₀ hk hsmall
    (row_price (K:=K) (i:=relationPower r t l) (t:=t) (q:=q) (hidx hw D hi).2.2 hq)
  exact ⟨f₀,m,hm,hm'.trans (Nat.pow_le_pow_right (by omega) (by unfold rowPower at hq; omega)),hr'⟩

end SarnakK.PrimeTransfer.ArchPeriod
