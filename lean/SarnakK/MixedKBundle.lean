module

public import SarnakK.MixedKNormalized
public import SarnakK.MixedKMultiple

/-!
# The two-step obstruction with a common scalar denominator

Only the input row complexity w is needed to request the central lift.
The price of the extra scalar denominator is included in the request.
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

theorem dilation_price {T : ℝ} {D w m c : ℕ} (_hD : 0 < D)
    (hm : 0 < m) (hm' : m ≤ D^w) (hc : 0 < c) (hc' : c ≤ D^w)
    (ht : 1 ≤ T) (ht' : T ≤ (D:ℝ)^w) :
    1 ≤ ((c*m:ℕ):ℝ)^2*T ∧ ((c*m:ℕ):ℝ)^2*T ≤ (D:ℝ)^(5*w) := by
  have h₁ : 1 ≤ ((c*m:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hc hm
  have h₂ : ((c*m:ℕ):ℝ) ≤ (D:ℝ)^(2*w) := by
    have h := Nat.mul_le_mul hc' hm'
    rw [← pow_add,← two_mul] at h
    exact_mod_cast h
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁) ht,?_⟩
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ 2) ht'
    (zero_le_one.trans ht) (sq_nonneg _)).trans_eq ?_
  rw [← pow_mul,← pow_add]
  congr 1
  omega

set_option maxHeartbeats 3200000 in
theorem mixed_bundle (R : ArchPeriod K) (P : BallSupply K) (e : Coordinates K)
    {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L R₀ C α γ d M₀ : ℝ} (hL : 0 < L) (hr : 0 < R₀) (hc : 0 < C)
    (hα : 0 < α) (hγ : 0 < γ) (hd : 0 < d) (hM₀ : 0 < M₀)
    (r s w : ℕ) (cost : LiftBudget) :
    let k := stageHeight K B s w cost
    let l := mixedOrder k (s+s)
    let t := outcomePower cost.loss (5*w)
    let q := rowPower r t l
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D j : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^(mixedPower t l*100+5*w+1) ≤ 2^i → 8+12*r+k+12 ≤ j →
      let h := v*H
      let T := X/(h:ℝ)
      let Y := T^dK
      ∀ {Z : Finset (𝓞 K)} {E G : Arcs Z (P.T (2^u))} {f : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {θ : ℝ},
      Rich Z (P.T (2^u)) E f h (2^u) N L X R₀ C θ → 0 < (P.T (2^u)).card →
      R.JointPackets E (α*Y) M₀ (γ*Y) (primeError (2^u)) X (d*X/h) j →
      LiftsOn e E X h D B (mixedRequest r s w (5*w)) cost →
      ∀ {A : Stage e r} {S : Finset (𝓞 K)} {τ H₀ T₀ : ℝ}
        {z : 𝓞 K → MvPolynomial J ℝ} {m : ℕ},
      G ⊆ E → Network G S τ → 1 ≤ τ*(D:ℝ)^w → Ends G (fun x => x.val ∈ S) →
      A.h = (h:ℝ) → A.d = s → A.law.B ≠ 0 → A.law.scale ≤ (D:ℝ)^w →
      Model A S z H₀ → RawBook A G s m T₀ → 0 < m → m ≤ D^w →
      1 ≤ T₀ → T₀ ≤ (D:ℝ)^w →
      (∃ c : ℕ, 0 < c ∧ c ≤ D^w ∧ ∃ (Q : 𝓞 K → (J → ℝ) → Fin r → ℝ)
          (V₀ : Fin r → J → ℝ),
        (∀ x ∈ S, ∀ i, IntFn A.d (fun t => Q x t i)) ∧
        RowHeight A S (c*m) Q (X^w) ∧ ‖V₀‖ ≤ X^w ∧
        RowChart (rowStage A (c*m) Q) V₀ S T (rowRadius e L R₀ l) ((D:ℝ)^w)) →
      ∃ n : ℕ, 0 < n ∧ n ≤ D^q ∧ RowRelation A S n ((D:ℝ)^q) := by
  intro k l t q
  filter_upwards [mixed_normalized R P e ha hb B J₀ v hv hL hr hc hα hγ hd hM₀ r s w
    (5*w) cost] with X hfinal
  intro i u H D j hw hi hpow hj h T Y Z E G f N θ rich hcard packet lifts A S τ H₀ T₀ z m
    hG hn hτ hend hh hs hlaw hscale hm hraw hm₀ hm' hT₀ hT₀' rows
  obtain ⟨c,hc₀,hc',Q,V₀,hQ,hheight,hV,hrow⟩ := rows
  have hd₀ : 0 < D := by omega
  have hd₁ : 1 ≤ (D:ℝ) := by exact_mod_cast hd₀
  have he := pow_le_pow_right₀ hd₁ (by omega : w ≤ 5*w)
  have hq : 2*w ≤ q := by unfold q rowPower t outcomePower jetPower; omega
  have hden : c*m ≤ D^q := by
    refine (Nat.mul_le_mul hc' hm').trans ?_
    rw [← pow_add,← two_mul]
    exact Nat.pow_le_pow_right hd₀ hq
  obtain ⟨h₁,h₂⟩ := dilation_price hd₀ hm₀ hm' hc₀ hc' hT₀ hT₀'
  have hT := hτ.trans (mul_le_mul_of_nonneg_left he hn.pos.le)
  refine ⟨c*m,Nat.mul_pos hc₀ hm₀,hden,?_⟩
  exact hfinal hw hi hpow hj rich hcard packet lifts hG hn hT hend hh hs hlaw
    (hscale.trans he) hm (hraw.multiple (dvd_mul_left m c)) (Nat.mul_pos hc₀ hm₀)
    h₁ h₂ hQ hheight hV (hrow.mono le_rfl he)

end SarnakK.PrimeTransfer.ArchPeriod
