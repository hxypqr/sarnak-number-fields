module

public import SarnakK.MixedKPrice

/-!
# A small horizontal relation from two-step polynomial comparisons

The Hessian here belongs to the central function after the bounded
left correction. The height of the relation is an explicit power of
the starting complexity. No flatness or mixed box estimate is assumed.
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

set_option maxHeartbeats 2500000 in
theorem central_window (R : ArchPeriod K) (A : BallSupply K)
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
        {N : ℕ} {θ : ℝ} {G : Arcs Z (A.T (2^u))},
      Rich Z (A.T (2^u)) E f h (2^u) N L X R₀ C θ → 0 < (A.T (2^u)).card →
      R.JointPackets E (α*Y) M₀ (γ*Y) (primeError (2^u)) X (d*X/h) j →
      G ⊆ E → ((D:ℝ)^t)⁻¹*(α*Y)*((A.T (2^u)).card:ℝ)^2 ≤ (G.card:ℝ) →
      ∀ (M : Fin r → J → ℝ) (law : SkewLaw r)
        (g : ↥Z → (J → ℝ) → (Fin r → ℝ) × ℝ),
      ‖M‖ ≤ X^k → law.B ≠ 0 → law.scale ≤ (D:ℝ)^t →
      Compared G law M g (logDisplacement T) ((D:ℝ)^t) →
      (∀ x, ContDiff ℝ ∞ (g x)) →
      let P := fun x => hessianJet (corrected law M (g x))
      Matches G (logDisplacement T) P l ((D:ℝ)^t) →
      Ends G (fun x => Level (P x) (l+1) ((D:ℝ)^t) ((D:ℝ)^t)) →
      ∃ w : Fin r → ℤ, w ≠ 0 ∧ (∀ i, |(w i:ℝ)| ≤ (D:ℝ)^relationPower r t l) ∧
        ‖transposed M w‖ ≤ (D:ℝ)^relationPower r t l := by
  have hp : 0 < mixedPower t l := by unfold mixedPower; omega
  have hp' : slopePower t l ≤ mixedPower t l := by unfold mixedPower; omega
  have he := eventually_indices ha hb B J₀ (eventually_ge_atTop 0) (eventually_ge_atTop 0)
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually
      (eventually_ge_atTop (max (max (2:ℝ) dK) (16*L*R₀+1))))
  filter_upwards [flatten_window (J × J) R A ha hb B J₀ v hv hL hr hc hα hγ hd hM₀ t l,
    mixed_window R A ha hb B J₀ v hv hL hr hc hα hγ hd M₀ r k,
    packet_room (B:=B) (J₀:=J₀) ha hb v hv (16*L*R₀),he,eventually_gt_atTop (0:ℝ)]
    with X hflat hmix hroom hidx hX
  intro i u H D j hw hi hpow hj h T Y Z E f N θ G hRich hcard hpacket hG hden
    M law g hM hlaw hscale hcomp hg P hmatch htop
  have hD : 0 < D := by omega
  have hc' := (hidx hw D hi).2.2
  simp only [max_le_iff] at hc'
  obtain ⟨⟨h₂,hdK⟩,hB⟩ := hc'
  have h₁ : 1 ≤ (D:ℝ) := by linarith
  have hDT : (D:ℝ) ≤ (D:ℝ)^t := le_self_pow₀ h₁ ht.ne'
  have hP (x : ↥Z) : Along (P x) l := hessianJet_along (corrected_smooth (hg x) law M) _
  have hpow' := (Nat.pow_le_pow_right hD (Nat.mul_le_mul_right 100 hp')).trans hpow
  obtain ⟨G',hG',hdense,a',hend⟩ := hflat hw hi hpow' (by omega : 2 ≤ j)
    hRich hcard hpacket hG hden P _ (h₁.trans hDT) le_rfl hP hmatch htop
  obtain ⟨hh,hvol,hu,hT,_⟩ := hroom hw hi hp hpow
  have hgap := hvol.trans ((le_self_pow₀ (by linarith : 1 ≤ (D:ℝ)^mixedPower t l)
    (by decide : (20:ℕ) ≠ 0)).trans hT)
  have hdisp := rich_displaced R hL hX hr hh hRich hgap
  let S := (D:ℝ)^t-1
  have hΔ : ∀ e ∈ G', ‖logDisplacement T e‖ ≤ S :=
    fun e he' => (hdisp.bounded (by positivity) e (hG (hG' he'))).trans
      (by unfold S; linarith)
  have hs : 0 ≤ S := sub_nonneg.mpr (h₁.trans hDT)
  have hf : ∀ e ∈ G', Flat (P e.2.1) l (S+1) ((D:ℝ)^derivativePower t l) a' := by
    intro e he'
    rw [show S+1 = (D:ℝ)^t by unfold S; ring]
    exact (hend _ he').2
  have ha' := differences_of_hessian (g:=g) (L:=law) (W:=M) hΔ (fun x =>
    hessianJet_hessian (corrected_smooth (hg x) law M)) hf
  obtain ⟨hscale',hcost,hS⟩ := mixed_price h₂ hscale (ι:=J)
    (by rw [Fintype.card_fin]; exact hdK) hs (sub_le_self _ zero_le_one) l
  have hden' : ((D:ℝ)^mixedPower t l)⁻¹*(α*Y)*((A.T (2^u)).card:ℝ)^2 ≤ (G'.card:ℝ) := by
    have hY : 0 < Y := by unfold Y T h; positivity
    have hpr : densityPower t (l+1) ≤ mixedPower t l := by unfold slopePower at hp'; omega
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ h₁ hpr)) (by positivity))
      (by positivity)) hdense
  obtain ⟨w,hne,hw',hl⟩ := hmix hw hi hp hpow hj hRich hcard hpacket
    (Finset.Subset.trans hG' hG) hden' M law _ _ g hM hlaw hscale' (by positivity)
    hcost hS (hcomp.subset hG') ha'
  obtain ⟨hx,hy⟩ := mixed_bound (r:=r) (t:=t) (l:=l) h₂
  exact ⟨w,hne,fun i => (hw' i).trans hy,hl.le.trans hx⟩

end SarnakK.PrimeTransfer.ArchPeriod
