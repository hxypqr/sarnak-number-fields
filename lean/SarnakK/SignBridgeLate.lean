module

public import SarnakK.SignBridgeParameters
public import SarnakK.SignBridgeAnnular
public import SarnakK.RaisingBridgeLate

/-!
# Sampling for sign descent on a late prime band

A single harmonic bound can be chosen to cover all dictionaries.
The experiment retains the sample and its absolute label bound at
the same time as the second moment estimates.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

set_option maxHeartbeats 2400000 in
theorem late_samples (e : Coordinates K) {L a : ℝ}
    (hL : 1 < L) (ha : 1 < a) (ha₂ : a ≤ 2) :
    ∃ c R₀ : ℝ, 1 ≤ c ∧ 0 < R₀ ∧ ∀ {R : ℝ}, R₀ ≤ R → ∀ {A H ε : ℝ}, 0 < A → c*A ≤ H → 0 < ε →
    ∃ ρ t : ℝ, 0 < ρ ∧ 0 < t ∧ ∀ (k : ℕ) {J B : ℝ}, 0 ≤ J → 0 ≤ B →
    ∀ᶠ i : ℕ in atTop, ∀ j ≥ i, ((j:ℝ)+1)^7 ≤ ((2^i : ℕ):ℝ) →
    ∀ {P : Finset (𝓞 K)} {h : ℕ} {Y : ℝ}
      (hh : 0 < h), ((j:ℝ)+1)^7 ≤ h → Real.log h ≤ B*((j:ℝ)+1) →
      ((2^i : ℕ) : ℝ)^(2*dK+1) ≤ Y → PrimeBand P i h a J Y →
      ∀ (U : Set (↥(cube e h) → ℂ)) (V : Set (↥(cube e (2^i*h)) → ℂ)),
      HasSignedCover U h k ρ → (∀ b ∈ U, ∀ v, ‖b v‖ ≤ 1) →
      (∀ v, ∃ b ∈ V, b v ≠ 0) →
      (∀ M : ℝ, 0 < M → RowApproximation e P M hh U V t) →
      ∀ W : AtomWindow (meshWords e (a^3*L) Y (2^i*h) V) R,
      ∀ X : 𝓞 K → ℂ, WaveCost (meshWords e L Y h U) A X →
      HasSample P (meshWords e L Y h U) W X A H ε := by
  obtain ⟨C,C',E,M,c,Z,R₀,_,hE,hM,hc,hZ,hR₀,hgeom⟩ := band_geometry e hL ha ha₂
  let b := ((tiles e (M+1)).card : ℝ)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨1+b,R₀,le_add_of_nonneg_right hb,hR₀,?_⟩
  intro R hlarge A H ε hA hH he
  have hR := hR₀.trans_le hlarge
  have h₁ : A ≤ H := (le_mul_of_one_le_left hA.le (le_add_of_nonneg_right hb)).trans hH
  have h₂ : b*A ≤ H := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) hA.le).trans hH
  have hH' := hA.trans_le h₁
  obtain ⟨ρ,t,hρ,hρ',ht,hr,ht'⟩ := accuracy_parameters hA hH' hR he
  refine ⟨ρ,t,hρ,ht,?_⟩
  intro k J B hJ hB
  have hparam := extended_table_parameters e k M R (S := C') hB hc.le hZ hJ hE.le hH'.le he hρ
  filter_upwards [hgeom,hparam] with i hg hp
  intro j hij hj P h Y hh hh' hlog hY hband U V hnet hu hv' hapx W X hX
  have hn : 1 ≤ ((2^i : ℕ) : ℝ) := by exact_mod_cast (one_le_pow₀ (n := i) (by decide : 1 ≤ (2:ℕ)))
  have hd : 0 < dK := Module.finrank_pos
  have G := hg hh ((pow_le_pow_right₀ hn (by omega : 2 ≤ 2*dK+1)).trans hY) hband
  have hsub := Finset.Subset.trans hband.narrow
    (annulus_widen (zero_lt_one.trans ha) ha₂ (Nat.cast_nonneg _))
  obtain ⟨T,hT,hcard,⟨net⟩⟩ := hnet
  let _ : Nonempty T := ⟨(net.cover 0 (Or.inl rfl)).choose⟩
  obtain ⟨m,θ,B₀,hm,hθ,hlen,hB₀,hB₀',hsamp⟩ := hp j hij hj hh hh' hlog hcard hband.ne
    hband.prime hsub hband.size hY G.hi.scale_pos.le G.hi.scale_upper
  obtain ⟨iP⟩ := primeAlphabetFintype hband.prime
  rw [← G.lo.words_eq] at hX ⊢
  revert W
  rw [← G.hi.words_eq]
  intro W
  have hhigher := G.high.trans (pow_le_pow_left₀ hR₀.le hlarge 2)
  exact samples_of_frame G.lo G.hi G.frame hband.ne hband.prime hM.le hZ (by positivity)
    (fun d => primeWeight_card hband.ne hband.prime hband.comparable d.val d.property)
    hθ net hu hv' hA h₁ hB₀ hB₀' hm hρ hρ' hρ.le hlen hr h₂ (hapx M hM)
    ((mul_le_mul_of_nonneg_right hhigher (by positivity)).trans ht') hsamp W hX

end SarnakK.WeightedDescent.Harmonic
