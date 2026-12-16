module

public import SarnakK.PhaseKJets

/-!
# Flattening jets on a dense subgraph at a marked scale
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

open SimLift MarkGraph Flatten OrdinaryLaw Malcev


open Filter

variable {a b : ℕ} {R : ArchPeriod K}

/- All coordinates of the gradient share one constant row on the retained
subgraph. Bounds are provided both in chart units and after rescaling by T. -/
set_option maxHeartbeats 4000000 in
theorem flat_at_scale (R : ArchPeriod K) (A : BallSupply K)
    (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L₀ R₀ C M₀ α γ δ : ℝ} (hl : 0 < L₀) (hr : 0 < R₀)
    (hc : 0 < C) (hm₀ : 0 < M₀) (hα : 0 < α) (hγ : 0 < γ) (hd : 0 < δ)
    (t d u₀ : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D j₀ : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^(slopePower t d*100) ≤ 2^i → 2 ≤ j₀ →
      let h := v*H
      let T := X/(h:ℝ)
      let Y := α*T^dK
      ∀ {Z : Finset (𝓞 K)} {E G : Arcs Z (A.T (2^u))} {F₀ : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {θ : ℝ},
      Rich Z (A.T (2^u)) E F₀ h (2^u) N L₀ X R₀ C θ → 0 < (A.T (2^u)).card →
      R.JointPackets E Y M₀ (γ*T^dK) (primeError (2^u)) X (δ*X/h) j₀ →
      G ⊆ E → ((D:ℝ)^t)⁻¹*Y*((A.T (2^u)).card:ℝ)^2 ≤ (G.card:ℝ) →
      ∀ {Ψ : ↥Z → Jet J J} {K₀ K₁ : ℝ},
      1 ≤ K₀ → K₀ ≤ (D:ℝ)^t → 0 ≤ K₁ → K₁ ≤ (D:ℝ)^t →
      (∀ z, Along (Ψ z) d) → Matches G (logDisplacement T) Ψ d K₀ →
      (Ends G fun z => Level (Ψ z) (d+1) K₀ K₁) →
      (Ends G fun z => ∀ j, |Ψ z j 0 Fin.elim0 0| ≤ X^u₀) →
      ∃ G' ⊆ G, ((D:ℝ)^slopePower t d)⁻¹*Y*((A.T (2^u)).card:ℝ)^2 ≤ (G'.card:ℝ) ∧
        ∃ W : J → ℝ, (∀ j, |W j| ≤ X^rowPower t d u₀) ∧
          (∀ j, |(T • W) j| ≤ X^rowPower t d u₀) ∧
          Ends G' (fun z => Flat (Ψ z) d K₀ ((D:ℝ)^derivativePower t d) W) := by
  let A₀ := C/α
  let m := cap J J d
  let c := max 3 (max (Fintype.card J:ℝ) (max (8*M₀*(m*A₀)^2)
    (4*m*A₀)))
  have h₀ := eventually_indices ha hb B J₀ (eventually_ge_atTop 0) (eventually_ge_atTop 0)
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually (eventually_ge_atTop c))
  filter_upwards [h₀,slope_window R A ha hb B J₀ v hv hl hr hc hα hγ hd M₀,
    eventually_ge_atTop (2:ℝ)] with X hc' hs hX
  intro i u H D j₀ hw hi hpow hj₀ h T Y Z E G F₀ N θ rich hcard packet hG hsize
    Ψ K₀ K₁ hk hk' h₁ h₁' hal hmatch hlast hfirst
  have hD := (hc' hw D hi).2.2
  unfold c at hD
  simp only [max_le_iff] at hD
  obtain ⟨hD,hI,hprice,hcap⟩ := hD
  have hd₀ : 1 ≤ (D:ℝ) := by linarith
  have hd' : 0 < (D:ℝ) := by linarith
  have hx : 0 < X := by linarith
  have hH : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hw.side_lower
  have hh : 0 < h := Nat.mul_pos hv (Nat.cast_pos.mp hH)
  have hT : 0 < T := by unfold T; positivity
  have hy : 0 < Y := by unfold Y; positivity
  have hA : 0 < A₀ := by unfold A₀; positivity
  have hp : 0 < slopePower t d := by unfold slopePower; omega
  obtain ⟨hz,herr,hno⟩ := hs hw hi hp hpow hj₀ rich hcard packet
  obtain ⟨hρ,hρ'⟩ := retained J J hd₀ hm₀ hA hprice hcap t
  have hscale : ((D:ℝ)^slopePower t d)⁻¹ ≤ finalDensity J J d M₀ A₀ ((D:ℝ)^t)⁻¹ :=
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ hd₀
      (show densityPower t (d+1) ≤ slopePower t d by unfold slopePower; omega))).trans hρ
  have hcost := cost_power J hD hI (show Power (D:ℝ) t K₀ from ⟨by linarith,hk'⟩)
    (show Power (D:ℝ) (slopePower t d*16) (((D:ℝ)^slopePower t d)^16)
      from ⟨by positivity,by rw [pow_mul]⟩) (show Power (D:ℝ) t K₁ from ⟨h₁,h₁'⟩) d
  have hDX : (D:ℝ) ≤ X := by
    have hdi := (Nat.le_self_pow (by positivity : slopePower t d*100 ≠ 0) D).trans hpow
    have hdi' : (D:ℝ) ≤ (2:ℝ)^i := by exact_mod_cast hdi
    have hlo := (le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
      (by decide : 2 ≠ 0)).trans hw.small_upper
    linarith [Real.log_le_sub_one_of_pos hx]
  obtain ⟨Ω,Λ,_,_,ν,D₀,_⟩ := packet.1
  have hp' : 0 < ((A.T (2^u)).card:ℝ) := Nat.cast_pos.mpr hcard
  obtain ⟨G',hsub,hcard',W,hflat⟩ :=
    flatten hy D₀ hm₀ hA hz hp' hG (by positivity : 0 < ((D:ℝ)^t)⁻¹) hsize
      (herr.trans hρ') (by positivity) (NoSlope_weaken hno hy hscale) hk h₁ hal hmatch hlast
  have hden := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale hy.le)
    (sq_nonneg _)).trans hcard'
  have hpos : 0 < (G'.card:ℝ) := lt_of_lt_of_le (by positivity) hden
  obtain ⟨edge,hedge⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  have hrow {B : ℝ} (hB : 0 ≤ B) (hB' : B ≤ X) (j : J) :
      |(B • W) j| ≤ X^rowPower t d u₀ :=
    (flat_row_size hB (zero_le_one.trans hk) (hflat edge hedge).1
      (hfirst edge (hsub hedge)).1 j).trans
      (row_price hX hd'.le hDX hB hB' hcost (by positivity) le_rfl)
  refine ⟨G',hsub,hden,W,fun j => by simpa using hrow zero_le_one (by linarith) j,
    hrow hT.le (div_le_self hx.le (by exact_mod_cast hh)),?_⟩
  have lift (z : ↥Z) (h : Flat (Ψ z) d K₀ (cost J K₀ (((D:ℝ)^slopePower t d)^16) K₁ d) W) :
      Flat (Ψ z) d K₀ ((D:ℝ)^derivativePower t d) W :=
    ⟨fun j u hu => (h.1 j u hu).trans hcost.2,
      fun n hn j a u hu => (h.2 n hn j a u hu).trans hcost.2⟩
  intro edge hedge
  exact ⟨lift _ (hflat edge hedge).1,lift _ (hflat edge hedge).2⟩

end SarnakK.PrimeTransfer.ArchPeriod
