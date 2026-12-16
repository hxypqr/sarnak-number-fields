module

public import SarnakK.RowsKIterate
public import SarnakK.PlaneKOne

/-!
# Instantiation of a single row step with a scalar lifting request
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

set_option maxHeartbeats 2600000 in
theorem single_step (R : ArchPeriod K) (e : Coordinates K) (P : BallSupply K)
    {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L R₀ C M₀ α γ δ : ℝ} (hl : 0 < L) (hr : 0 < R₀) (hc : 0 < C) (hm₀ : 0 < M₀)
    (hα : 0 < α) (hγ : 0 < γ) (hd : 0 < δ) (s p : ℕ) (g : LiftBudget) :
    let k := terminalPower K g.modulus B s
    let m := g.loss
    ∀ U : ℝ, 0 ≤ U → ∀ᶠ X : ℝ in atTop,
      ∀ {i u H D j₀ : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^coordScale s k m p ≤ 2^i → 2 ≤ j₀ →
      let h := v*H
      let T := X/(h:ℝ)
      ∀ {Z : Finset (𝓞 K)} {E : Arcs Z (P.T (2^u))} {F : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {θ : ℝ},
      Rich Z (P.T (2^u)) E F h (2^u) N L X R₀ C θ → 0 < (P.T (2^u)).card →
      R.JointPackets E (α*T^dK) M₀ (γ*T^dK) (primeError (2^u)) X (δ*X/h) j₀ →
      LiftsOn e E X h D B (rowRequest s p) g →
      RowStep e E X T U h D s p (nextPrice s k m p) := by
  intro k m U hU
  have hc' := eventually_indices ha hb B J₀ (eventually_ge_atTop 0) (eventually_ge_atTop 0)
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop C))
  filter_upwards [one_coordinate R e P ha hb B J₀ v hv hl hr hc hm₀ hα hγ hd s k m p U hU,
    hc',eventually_ge_atTop (1:ℝ)] with X hone hx hX
  intro i u H D j₀ w hi hpow hj h T Z E F N θ rich hp packet hlift r A G S τ H₀ T₀ z b₀
    hG hn hτ hend hh hs hm hraw hb₀ ht ht' l
  have hD : 1 ≤ D := by omega
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hH : 0 < H := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) w.side_lower)
  obtain ⟨A',W,z',hh',hs',hzero,hmodel,hbook,he⟩ :=
    raw_scalar hm (by rw [hs]; exact hraw) hb₀ ht hend l
  have h₁ := hh'.trans hh
  have h₂ := hs'.trans hs
  have ho : Outcome A' W G S z' 1 ((b₀:ℝ)^2*T₀) (T^dK) (X^k) (D^m) := by
    simpa only [rowRequest,pow_zero] using hlift hG hn hτ h₁ h₂
      (hzero.le.trans (by positivity : (0:ℝ) ≤ (D:ℝ)^p)) (z:=z')
      (by simpa only [rowRequest,pow_zero] using hmodel) hbook ht'
  obtain ⟨G',q,Q,V₀,hsub,hden,hq,hq',hw,hv'⟩ :=
    hone w hi hpow hj rich hp packet hG h₁ h₂ ht' ho
  let f := coordLoss s k m p
  let j := coordHeight s k m p
  let good := fun x => RowFit A l x (q*b₀) V₀ T U (X^j) ((D:ℝ)^f)
  have hgood : Ends G' (fun x => good x.val) := by
    have hf (x : ↥Z) (hx : x.val ∈ S) := fit_of_residual (i:=l) (m:=q)
      (Q:=Q x.val) (W:=V₀) (T:=T) (U:=U) (L:=X^j) (B:=(D:ℝ)^f)
      hs (he _ hx) ((hmodel.central _ x.property).1.trans h₂.le)
    intro a ha'
    obtain ⟨h₃,h₄⟩ := hend _ (hsub ha')
    obtain ⟨⟨ha,hb,hc⟩,⟨hd,he,hf'⟩⟩ := hv' a ha'
    exact ⟨hf _ h₃ ha hb hc,hf _ h₄ hd he hf'⟩
  obtain ⟨F',hF,S',hS,hn',hend',hgood'⟩ := network_density rich (Nat.mul_pos hv hH)
    (zero_lt_one.trans_le hX) hD (hx w D hi).2.2 hp hn hend hsub hgood hden
  let n := nextPrice s k m p
  have hfn : f+1 ≤ n := by unfold f n nextPrice; omega
  have hjn : j ≤ n := by unfold j n nextPrice; omega
  refine ⟨F',hF,S',hS,_,hn',network_exponent hD hfn,hend',q,hq,
    hq'.trans (Nat.pow_le_pow_right hD (Nat.le_of_succ_le hfn)),V₀,
    hw.trans (pow_le_pow_right₀ hX hjn),fun x hx => ?_⟩
  exact (hgood' x hx).mono (pow_le_pow_right₀ hX hjn)
    (pow_le_pow_right₀ hD' (Nat.le_of_succ_le hfn))

end SarnakK.PrimeTransfer.ArchPeriod
