module

public import SarnakK.PlaneKApprox

/-!
# Simultaneous logarithmic approximation of a scalar coordinate on a subgraph

The graph is extracted inside the input lift. This allows repeated use for the
rows of a horizontal polynomial map. Both the denominator and the loss are
independent of the chart radius.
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


open SimLift MarkGraph Flatten OrdinaryLaw Filter MixedCentral MvPolynomial

set_option maxHeartbeats 3800000 in
theorem one_coordinate (R : ArchPeriod K) (e : Coordinates K) (P : BallSupply K)
    {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L R₀ C M₀ α γ δ : ℝ} (hl : 0 < L) (hr : 0 < R₀) (hc : 0 < C) (hm₀ : 0 < M₀)
    (hα : 0 < α) (hγ : 0 < γ) (hd : 0 < δ) (s k m p : ℕ) :
    ∀ U : ℝ, 0 ≤ U → ∀ᶠ X : ℝ in atTop,
      ∀ {i u H D j₀ : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^coordScale s k m p ≤ 2^i → 2 ≤ j₀ →
      let h := v*H
      let T := X/(h:ℝ)
      ∀ {Z : Finset (𝓞 K)} {E G : Arcs Z (P.T (2^u))} {F : ↥Z → 𝓞 K → ℂ} {N : ℕ} {θ : ℝ},
      Rich Z (P.T (2^u)) E F h (2^u) N L X R₀ C θ → 0 < (P.T (2^u)).card →
      R.JointPackets E (α*T^dK) M₀ (γ*T^dK) (primeError (2^u)) X (δ*X/h) j₀ →
      G ⊆ E →
      ∀ {A : Stage e 0} {W : EdgeBook e 0 Z (P.T (2^u))}
        {z : 𝓞 K → MvPolynomial J ℝ} {H₀ T₀ : ℝ} {S : Finset (𝓞 K)},
        A.h = (h:ℝ) → A.d = s → T₀ ≤ (D:ℝ)^p →
        Outcome A W G S z H₀ T₀ (T^dK) (X^k) (D^m) →
        ∃ (G' : Arcs Z (P.T (2^u))) (q : ℕ) (Q : 𝓞 K → MvPolynomial J ℤ) (V₀ : J → ℝ),
          G' ⊆ G ∧ ((D:ℝ)^coordLoss s k m p)⁻¹*T^dK*((P.T (2^u)).card:ℝ)^2 ≤ (G'.card:ℝ) ∧
          0 < q ∧ q ≤ D^coordLoss s k m p ∧ ‖V₀‖ ≤ X^coordHeight s k m p ∧
          Ends G' fun x => (Q x.val).totalDegree ≤ s ∧
            (∀ a, |(MvPolynomial.C (q:ℝ)*z x.val-realPoly (Q x.val)).coeff a| ≤ X^coordHeight s k m p) ∧
            ∀ u, ‖u‖ ≤ U → |(q:ℝ)*eval (chartTime e x.val T u) (z x.val) -
              eval (chartTime e x.val T u) (realPoly (Q x.val)) - pair V₀ u| ≤
              (D:ℝ)^coordLoss s k m p := by
  intro U hu
  let t := m+p+1
  let u₀ := k+s+1
  let d := 2*u₀
  let c := max 2 (max U (max (dK:ℝ) α⁻¹))
  have h₀ := eventually_indices ha hb B J₀ (eventually_ge_atTop 0) (eventually_ge_atTop 0)
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually (eventually_ge_atTop c))
  filter_upwards [h₀,coordinate_graph e P ha hb B J₀ v hv hl hr α s k m p,
    flat_at_scale R P ha hb B J₀ v hv hl hr hc hm₀ hα hγ hd t d u₀, eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (termCount J s),eventually_ge_atTop (‖(arch_time_coordinates e).choose‖*L)]
    with X hc' hg hf hx hcount hcentre
  intro i u H D j₀ hw hi hpow hj₀ h T Z E G F N θ rich hcard pkt hG A W z H₀ T₀ S hh hs ht hres
  have hd' := (hc' hw D hi).2.2
  simp only [c,max_le_iff] at hd'
  obtain ⟨hd',hu',hdim,hα'⟩ := hd'
  have hD : 1 ≤ (D:ℝ) := by linarith
  have hDn : 1 ≤ D := by omega
  have hdx : (D:ℝ) ≤ X := by
    have hdi := (Nat.le_self_pow (coordScale_pos s k m p).ne' D).trans hpow
    have hdi' : (D:ℝ) ≤ (2:ℝ)^i := by exact_mod_cast hdi
    refine hdi'.trans ((le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide : 2 ≠ 0)).trans ?_)
    exact hw.small_upper.trans (Real.log_le_self (by linarith))
  have hpt := (Nat.pow_le_pow_right hDn
    (show t ≤ coordScale s k m p by unfold coordScale t; omega)).trans hpow
  have hpf := (Nat.pow_le_pow_right hDn
    (show slopePower t d*100 ≤ coordScale s k m p by unfold coordScale t d u₀; omega)).trans hpow
  obtain ⟨G₁,hG₁,hvol,q,R',hq,hq',hrat,hmatch,hlev,hfirst⟩ :=
    hg hw hi hpt rich hG hh hs ht hres
  obtain ⟨G₂,hG₂,hsize,W',hw',_,hflat⟩ :=
    hf hw hi hpf hj₀ rich hcard pkt (hG₁.trans hG) hvol (one_le_pow₀ hD : 1 ≤ (D:ℝ)^t)
      le_rfl zero_le_one (one_le_pow₀ hD)
      (fun x => liftedJet_along e x.val T (z x.val-R' x.val) d) hmatch hlev hfirst
  have hvertex (x : 𝓞 K) (hx' : x ∈ annulus K L X)
      (hr' : RowCorrection (z x) (R' x) q s k X)
      (hf' : Flat (liftedJet e x T (z x-R' x)) d ((D:ℝ)^t) ((D:ℝ)^derivativePower t d) W') :=
    approximate_vertex (p:=p) hx hd' hdx hdim hu hu' hq hq' hcount
      (centre_time_size e (by linarith) hcentre hx') hr' hf'
  choose! Q hQ using hvertex
  have hqx : (q:ℝ) ≤ X^m := by
    have hqD : (q:ℝ) ≤ (D:ℝ)^m := by exact_mod_cast hq'
    exact hqD.trans (pow_le_pow_left₀ (by positivity) hdx _)
  refine ⟨G₂,q,Q,fun j => (q:ℝ)/(2*Real.pi)*W' j,hG₂.trans hG₁,?_,hq,
    hq'.trans (Nat.pow_le_pow_right hDn (by dsimp only [coordLoss]; omega)),
    scaled_row (by linarith) hqx hw',?_⟩
  · exact (coord_volume (N:=((P.T (2^u)).card:ℝ)) hD hα hα' (pow_nonneg
      (by unfold T; positivity) _) (show slopePower t d + 1 ≤ coordLoss s k m p by
        dsimp only [t,d,u₀,coordLoss]; omega)).trans hsize
  intro a ha'
  exact ⟨hQ _ (rich.centre a.1.1.property) (hrat a (hG₂ ha')).1 (hflat a ha').1,
    hQ _ (rich.centre a.2.1.property) (hrat a (hG₂ ha')).2 (hflat a ha').2⟩

end SarnakK.PrimeTransfer.ArchPeriod
