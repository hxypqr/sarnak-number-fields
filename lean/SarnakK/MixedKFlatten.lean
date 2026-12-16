module

public import SarnakK.MixedKWindow
public import SarnakK.PhaseKExpenses

/-!
# Uniform derivative descent at a marked scale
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

variable {R : ArchPeriod K} {χ : R.Torus →ₜ* Circle}
  {a u : Fin (Module.finrank ℚ K) → ℝ} {δ ρ Y C W ε η T B L : ℝ} {P : ℕ}
  {Z Q : Finset (𝓞 K)} {E F : Arcs Z Q}

variable {Δ : ((↥Z × ↥Q) × (↥Z × ↥Q)) → Fin (Module.finrank ℚ K) → ℝ}

open Flatten MarkGraph OrdinaryLaw Filter

set_option maxHeartbeats 1600000 in
theorem flatten_window (κ : Type) [Fintype κ] (R : ArchPeriod K) (A : BallSupply K)
    {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L R₀ C α γ d M₀ : ℝ} (hL : 0 < L) (hr : 0 < R₀) (hc : 0 < C)
    (hα : 0 < α) (hγ : 0 < γ) (hd : 0 < d) (hM₀ : 0 < M₀) (t l : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D j : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^(slopePower t l*100) ≤ 2^i → 2 ≤ j →
      let h := v*H
      let T := X/(h:ℝ)
      let Y := T^dK
      ∀ {Z : Finset (𝓞 K)} {E : Arcs Z (A.T (2^u))} {f : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {θ : ℝ} {G : Arcs Z (A.T (2^u))},
      Rich Z (A.T (2^u)) E f h (2^u) N L X R₀ C θ → 0 < (A.T (2^u)).card →
      R.JointPackets E (α*Y) M₀ (γ*Y) (primeError (2^u)) X (d*X/h) j →
      G ⊆ E → ((D:ℝ)^t)⁻¹*(α*Y)*((A.T (2^u)).card:ℝ)^2 ≤ (G.card:ℝ) →
      ∀ (P : ↥Z → Jet J κ) (K₀ : ℝ), 1 ≤ K₀ → K₀ ≤ (D:ℝ)^t →
      (∀ x, Along (P x) l) → Matches G (logDisplacement T) P l K₀ →
      Ends G (fun x => Level (P x) (l+1) K₀ ((D:ℝ)^t)) →
      ∃ G' ⊆ G, ((D:ℝ)^densityPower t (l+1))⁻¹*(α*Y)*((A.T (2^u)).card:ℝ)^2 ≤
          (G'.card:ℝ) ∧
        ∃ a, Ends G' fun x => Flat (P x) l K₀ ((D:ℝ)^derivativePower t l) a := by
  let c := max (max (3:ℝ) dK) (max (8*M₀*(cap J κ l*(C/α))^2) (4*cap J κ l*(C/α)))
  have he := eventually_indices ha hb B J₀ (eventually_ge_atTop 0) (eventually_ge_atTop 0)
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually (eventually_ge_atTop c))
  filter_upwards [slope_window R A ha hb B J₀ v hv hL hr hc hα hγ hd M₀,
    he,eventually_gt_atTop (0:ℝ)] with X hs hconst hX
  intro i u H D j hw hi hpow hj h T Y Z E f N θ G he hcard ht hG hG' P K₀ hk hk' hjet hmatch hlevel
  have hh : 0 < H := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hw.side_lower)
  have hY : 0 < α*Y := by unfold Y T h; positivity
  have hD := (hconst hw D hi).2.2
  unfold c at hD
  simp only [max_le_iff] at hD
  obtain ⟨⟨h₃,hdK⟩,h₁,h₂⟩ := hD
  have hD' : 1 ≤ (D:ℝ) := by linarith
  have hD₀ : 0 < (D:ℝ) := by linarith
  have hp : 0 < slopePower t l := by unfold slopePower; omega
  obtain ⟨hz,herr,hno⟩ := hs hw hi hp hpow hj he hcard ht
  obtain ⟨hden,hpr⟩ := retained J κ hD' hM₀ (div_pos hc hα) h₁ h₂ t
  have hm : ((D:ℝ)^slopePower t l)⁻¹ ≤ finalDensity J κ l M₀ (C/α) ((D:ℝ)^t)⁻¹ :=
    (inv_anti₀ (by positivity : 0 < (D:ℝ)^densityPower t (l+1))
      (pow_le_pow_right₀ hD' (Nat.le_succ _))).trans hden
  obtain ⟨Ω,I,_,_,ν,U,_⟩ := ht.1
  obtain ⟨G',hG₁,hG₂,a',ha'⟩ := Flatten.flatten hY U hM₀ (div_pos hc hα) hz
    (Nat.cast_pos.mpr hcard) hG (by positivity) hG' (herr.trans hpr)
    (by positivity) (NoSlope_weaken hno hY hm) hk (by positivity) hjet hmatch hlevel
  refine ⟨G',hG₁,le_trans (by gcongr) hG₂,a',?_⟩
  have hk₀ : 0 ≤ K₀ := zero_le_one.trans hk
  have hprice := cost_power J h₃ (by rw [Fintype.card_fin]; exact hdK)
    (show Power (D:ℝ) t K₀ from ⟨hk₀,hk'⟩)
    (show Power (D:ℝ) (slopePower t l*16) (((D:ℝ)^slopePower t l)^16) from
      ⟨by positivity,by rw [pow_mul]⟩)
    (show Power (D:ℝ) t ((D:ℝ)^t) from ⟨by positivity,le_rfl⟩) l
  have hflat (x : ↥Z) (h : Flat (P x) l K₀
      (Flatten.cost J K₀ (((D:ℝ)^slopePower t l)^16) ((D:ℝ)^t) l) a') :
      Flat (P x) l K₀ ((D:ℝ)^derivativePower t l) a' :=
    ⟨fun i u hu => (h.1 i u hu).trans hprice.2,
      fun n hn i α u hu => (h.2 n hn i α u hu).trans hprice.2⟩
  exact fun e he' => ⟨hflat _ (ha' e he').1,hflat _ (ha' e he').2⟩

end SarnakK.PrimeTransfer.ArchPeriod
