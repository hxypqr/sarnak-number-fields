module

public import SarnakK.MixedKFinal
public import SarnakK.MixedKMatch

/-!
# A mixed obstruction from bounded errors on a fixed logarithmic ball
-/

@[expose] public section
noncomputable section
namespace SarnakK.MixedCentral
open Flatten SimLift

def jetPower (t : ℕ) := 1 + t + gaugePower t (gaugePower t t)

theorem jet_price {D : ℝ} {t l r : ℕ} {ι : Type} [Fintype ι]
    {L : SkewLaw r} (hD : 2 ≤ D) (hs : L.scale ≤ D^t)
    (hc : 2*jetCost ι (l+3) ≤ D) :
    jetCost ι (l+3) * (2*cost L (cost L (D^t))) ≤ D^jetPower t := by
  have h₁ : 1 ≤ D := by linarith
  have h₀ : 0 < D := by linarith
  have hw : Power D t L.scale := ⟨L.pos,hs⟩
  have ht : Power D t (D^t) := ⟨by positivity,le_rfl⟩
  have hh := gauge_price hD hw (gauge_price hD hw ht)
  rw [← mul_assoc,mul_comm _ 2,jetPower,pow_add]
  exact mul_le_mul (hc.trans (le_self_pow₀ h₁ (by omega))) hh.2 hh.1 (by positivity)

end SarnakK.MixedCentral

namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

open MarkGraph OrdinaryLaw Filter Flatten
open scoped ContDiff

set_option maxHeartbeats 2500000 in
theorem central_ball (R : ArchPeriod K) (A : BallSupply K)
    {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L R₀ C α γ d M₀ : ℝ} (hL : 0 < L) (hr : 0 < R₀) (hc : 0 < C)
    (hα : 0 < α) (hγ : 0 < γ) (hd : 0 < d) (hM₀ : 0 < M₀)
    (r k t l : ℕ) (ht : 0 < t) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D j : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^(mixedPower (jetPower t) l*100) ≤ 2^i → 8+12*r+k+12 ≤ j →
      let h := v*H
      let T := X/(h:ℝ)
      let Y := T^dK
      ∀ {Z : Finset (𝓞 K)} {E : Arcs Z (A.T (2^u))} {f : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {θ : ℝ} {G : Arcs Z (A.T (2^u))},
      Rich Z (A.T (2^u)) E f h (2^u) N L X R₀ C θ → 0 < (A.T (2^u)).card →
      R.JointPackets E (α*Y) M₀ (γ*Y) (primeError (2^u)) X (d*X/h) j →
      G ⊆ E → ((D:ℝ)^t)⁻¹*(α*Y)*((A.T (2^u)).card:ℝ)^2 ≤ (G.card:ℝ) →
      ∀ (M : Fin r → J → ℝ) (law : SkewLaw r)
        (g : ↥Z → (J → ℝ) → (Fin r → ℝ) × ℝ),
      ‖M‖ ≤ X^k → law.B ≠ 0 → law.scale ≤ (D:ℝ)^t →
      BallCompared G law M g (logDisplacement T) l ((D:ℝ)^t) →
      (∀ x, ContDiff ℝ ∞ (g x)) →
      let P := fun x => hessianJet (corrected law M (g x))
      Ends G (fun x => Level (P x) (l+1) ((D:ℝ)^jetPower t) ((D:ℝ)^t)) →
      ∃ w : Fin r → ℤ, w ≠ 0 ∧ (∀ i, |(w i:ℝ)| ≤ (D:ℝ)^relationPower r (jetPower t) l) ∧
        ‖transposed M w‖ ≤ (D:ℝ)^relationPower r (jetPower t) l := by
  have hp : 0 < mixedPower (jetPower t) l := by unfold mixedPower; omega
  have hp' : 0 < jetPower t := by unfold jetPower; omega
  have he := eventually_indices ha hb B J₀ (eventually_ge_atTop 0) (eventually_ge_atTop 0)
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually
      (eventually_ge_atTop (max (max (2:ℝ) (2*jetCost J (l+3))) (16*L*R₀+((l:ℝ)+3)^2))))
  filter_upwards [central_window R A ha hb B J₀ v hv hL hr hc hα hγ hd hM₀ r k (jetPower t) l hp',
    packet_room (B:=B) (J₀:=J₀) ha hb v hv (16*L*R₀),he,eventually_gt_atTop (0:ℝ)]
    with X hcen hroom hidx hX
  intro i u H D j hw hi hpow hj h T Y Z E f N θ G hRich hcard hpacket hG hden
    M law g hM hlaw hscale hcomp hg P htop
  have hD : 0 < D := by omega
  have hc' := (hidx hw D hi).2.2
  simp only [max_le_iff] at hc'
  obtain ⟨⟨h₂,hjet⟩,hB⟩ := hc'
  have h₁ : 1 ≤ (D:ℝ) := by linarith
  have hDT : (D:ℝ) ≤ (D:ℝ)^t := le_self_pow₀ h₁ ht.ne'
  have htp : (D:ℝ)^t ≤ (D:ℝ)^jetPower t :=
    pow_le_pow_right₀ h₁ (by unfold jetPower; omega)
  obtain ⟨hh,hvol,hu,hT,_⟩ := hroom hw hi hp hpow
  have hgap := hvol.trans ((le_self_pow₀ (by linarith : 1 ≤ (D:ℝ)^mixedPower (jetPower t) l)
    (by decide : (20:ℕ) ≠ 0)).trans hT)
  have hdisp := rich_displaced R hL hX hr hh hRich hgap
  have hΔ : ∀ e ∈ G, ‖logDisplacement T e‖ + ((l:ℝ)+3)^2 ≤ (D:ℝ)^jetPower t :=
    fun e he' => (add_le_add (hdisp.bounded (by positivity) e (hG he')) le_rfl).trans
      ((hB.trans hDT).trans htp)
  have hm := hcomp.matches (by positivity) (jet_price h₂ hscale hjet) hΔ hg htop
  have hY : 0 < Y := by unfold Y T h; positivity
  have hden' := le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (inv_anti₀ (by positivity) htp) (show 0 ≤ α*Y by positivity))
    (show 0 ≤ ((A.T (2^u)).card:ℝ)^2 by positivity)) hden
  refine hcen hw hi hpow hj hRich hcard hpacket hG hden' M law g hM hlaw (hscale.trans htp)
    (hcomp.samples htp) hg hm ?_
  intro e he'
  obtain ⟨hx,hy⟩ := htop e he'
  exact ⟨fun i α u hu => (hx i α u hu).trans htp,fun i α u hu => (hy i α u hu).trans htp⟩

end SarnakK.PrimeTransfer.ArchPeriod
