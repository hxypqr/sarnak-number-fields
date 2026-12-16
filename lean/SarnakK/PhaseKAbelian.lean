module

public import SarnakK.PhaseKWindowSlope
public import SarnakK.PhaseKExpenses

/-!
# From polynomially bounded corrected gradients to a common row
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

/- All numerical hypotheses of the abelian descent follow from a
single power restriction on the complexity of a marked window. -/
set_option maxHeartbeats 4000000 in
theorem good_at_scale (R : ArchPeriod K) (A : BallSupply K)
    (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L L₀ R₀ C M₀ α γ δ : ℝ} (_hL : 0 < L) (hl : 0 < L₀) (hr : 0 < R₀)
    (hc : 0 < C) (hm₀ : 0 < M₀) (hα : 0 < α) (hγ : 0 < γ) (hd : 0 < δ)
    (t d u₀ : ℕ) (_ht : 0 < t) :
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
      ∀ {e : Coordinates K} {ι : Type} {I : ι → Set (𝓞 K)} {x : ι → 𝓞 K}
        {p : Presentation} {𝓜 : Realization p} {j : Fin p.dim} {l : ℤ} {s : ℕ}
        {F : ι → Space p.dim → ℂ} {g : ι → Fin p.dim → MvPolynomial J ℝ},
      NilSize 𝓜 s D → (∀ i, i ≤ j) → SingleCenter 𝓜 j →
      (∀ x y : 𝓜.G, Commute x y) → (∀ i, p.chart.Observable p.L (F i)) →
      (∀ i x t, F i (𝓜.law.coord (x*𝓜.law.axis j t)) =
        fourier l (t : AddCircle (1:ℝ)) * F i (𝓜.law.coord x)) →
      ∀ {Ψ : ↥Z → Jet J J} {K₀ K₁ : ℝ} {idx : ↥Z → ι},
      1 ≤ K₀ → K₀ ≤ (D:ℝ)^t → 0 ≤ K₁ → K₁ ≤ (D:ℝ)^t →
      (∀ z, Along (Ψ z) d) → Matches G (logDisplacement T) Ψ d K₀ →
      (Ends G fun z => Level (Ψ z) (d+1) K₀ K₁) →
      (Ends G fun z => ∀ j, |Ψ z j 0 Fin.elim0 0| ≤ X^u₀) →
      Function.Injective idx → (∀ i, LogBox (x i) (I i) T H L K₀) →
      (Ends G fun z => Corrected e (x (idx z)) (I (idx z))
        (g (idx z) j) l T (D^t) (Ψ z)) →
      GoodVertices e x I (fun i n => F i (coords (g i) (rawTime e n))) X H D
        (totalPower t d) (rowPower t d u₀) := by
  let A₀ := C/α
  let m := cap J J d
  let c := max 3 (max (Fintype.card J:ℝ) (max (8*M₀*(m*A₀)^2)
    (max (4*m*A₀) (max ((v:ℝ)^dK/α) ((dK:ℝ)*(2*L))))))
  have h₀ := eventually_indices ha hb B J₀ (eventually_ge_atTop 0) (eventually_ge_atTop 0)
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually (eventually_ge_atTop c))
  filter_upwards [h₀,slope_window R A ha hb B J₀ v hv hl hr hc hα hγ hd M₀,
    eventually_ge_atTop (2:ℝ)] with X hc' hs hX
  intro i u H D j₀ hw hi hpow hj₀ h T Y Z E G F₀ N θ rich hcard packet hG hsize
    e ι I x p 𝓜 j l s F g hm hj hsc hab hf hfreq Ψ K₀ K₁ idx hk hk' h₁ h₁' hal hmatch
    hlast hfirst hidx hbox hcorrect
  have hD := (hc' hw D hi).2.2
  unfold c at hD
  simp only [max_le_iff] at hD
  obtain ⟨hD,hI,hprice,hcap,hvol,hL'⟩ := hD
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
  apply good_of_corrected hm hj hsc hab hf hfreq rich packet.1 hy hm₀ hA hz hcard hG
    (by positivity : 0 < ((D:ℝ)^t)⁻¹) hsize (herr.trans hρ') (by positivity)
    (NoSlope_weaken hno hy hscale) hk h₁ hal hmatch hlast hfirst hidx hbox _ hT.le hH
  · have h₄ := packing_price (d:=dK) (j:=totalPower t d) hd₀ hx hH
      (Nat.cast_pos.mpr hv) hα hvol (by unfold totalPower slopePower; omega) hρ
    simpa only [Y,T,h,Nat.cast_mul] using h₄
  · rw [Nat.cast_pow]
    exact cost_price hd₀ hcost.2 hcost.1 hL'
  · exact row_price hX hd'.le hDX hT.le (div_le_self hx.le (by exact_mod_cast hh))
      hcost (by positivity) le_rfl
  intro a ha'
  have up : D^t ≤ D^totalPower t d :=
    Nat.pow_le_pow_right (by omega) (by unfold totalPower; omega)
  have lift {z : ↥Z} (hz : Corrected e (x (idx z)) (I (idx z))
      (g (idx z) j) l T (D^t) (Ψ z)) :
      Corrected e (x (idx z)) (I (idx z)) (g (idx z) j) l T (D^totalPower t d) (Ψ z) := by
    obtain ⟨m,Q,f,h₁,h₂,h₃⟩ := hz
    exact ⟨m,Q,f,h₁,h₂.trans up,h₃⟩
  exact ⟨lift (hcorrect a ha').1,lift (hcorrect a ha').2⟩

end SarnakK.PrimeTransfer.ArchPeriod
