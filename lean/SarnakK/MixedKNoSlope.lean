module

public import SarnakK.MixedKObstruction
public import SarnakK.SignBridgeFlatMain

/-!
# Ruling out displacement slopes using modulated prime sums

There is no hypothesis on the initial size of the slope. Normalizing
a violating relation moves it into the available frequency band.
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

open Flatten

theorem Displaced.subset (h : R.Displaced E Δ T B) (hf : F ⊆ E) : R.Displaced F Δ T B :=
  fun x y p q he => h x y p q (hf he)

theorem Displaced.noSlope (hd : R.Displaced E Δ T B)
    (hp : R.PacketBound E Y C W δ ρ ε)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2)
    (hT : 0 < T) (hP : 0 < P) (hL : 0 < L) (hη : 0 < η)
    (ht : (dK:ℝ)*((P*(2*Real.pi*T*L+R.rounding))*(2*δ)) ≤ 1/4)
    (hl : 16/ρ + R.rounding < 2*Real.pi*T*L)
    (hr : P*(2*Real.pi*η+(dK:ℝ)*(R.rounding*(B/T))) ≤ 1/2)
    (hY : 0 < Y) (hq : 0 < (Q.card:ℝ)) {θ : ℝ}
    (hdense : 4*(C/(P:ℝ)*(Z.card:ℝ)^2 + ε^2*W*Z.card) < θ * Y^2) :
    NoSlope E Δ Y Q.card θ (L/η) := by
  intro F hF hcard b w M hM he
  by_contra! hw
  have hw' : 0 < ‖w‖ := lt_trans (mul_pos (div_pos hL hη) (zero_lt_one.trans_le hM)) hw
  let s := L/‖w‖
  have hs : 0 < s := div_pos hL hw'
  have hsm : s*M ≤ η := by
    unfold s
    rw [div_mul_eq_mul_div,div_le_iff₀ hw']
    rw [div_mul_eq_mul_div,div_lt_iff₀ hη] at hw
    exact hw.le.trans_eq (mul_comm _ _)
  have hn : ‖s • w‖ = L := by
    rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact div_mul_cancel₀ L hw'.ne'
  have hi : θ * Y^2 ≤ Y/(Q.card:ℝ)^2 * (F.card:ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ Y/(Q.card:ℝ)^2))
    apply le_of_eq
    field_simp
  apply (hdense.trans_le hi).not_ge
  refine (hd.subset hF).resonance_bound (u:=s • w) hp hF hδ hδ' hρ hρ' hT hP
    (by rw [hn]; exact ht) (by rw [hn]; exact hl) hr (fun x => s*b x) ?_
  intro e h
  refine ⟨0,?_⟩
  rw [Int.cast_zero,sub_zero,← mul_sub,show pair (s • w) (Δ e) = s * pair w (Δ e) by
    simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc],← mul_add,
    abs_mul,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left (he e h) hs.le).trans hsm

variable {κ : Type} [Fintype κ] {d : ℕ} {θ A D M e ξ : ℝ}
    {f : ↥Z → Jet (Fin (Module.finrank ℚ K)) κ}

theorem Displaced.flatten (hd : R.Displaced E Δ T B)
    (hp : R.PacketBound E Y C W δ ρ ε) (hj : Joint E Y C W e ξ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2)
    (hT : 0 < T) (hP : 0 < P) (hL : 0 < L) (hη : 0 < η)
    (ht : (dK:ℝ)*((P*(2*Real.pi*T*L+R.rounding))*(2*δ)) ≤ 1/4)
    (hl : 16/ρ + R.rounding < 2*Real.pi*T*L)
    (hr : P*(2*Real.pi*η+(dK:ℝ)*(R.rounding*(B/T))) ≤ 1/2)
    (hY : 0 < Y) (hq : 0 < (Q.card:ℝ)) (hc : 0 < C)
    (hA : 0 < A) (hZ : (Z.card:ℝ) ≤ A*Y)
    (hF : F ⊆ E) (hθ : 0 < θ) (hcard : θ*Y*(Q.card:ℝ)^2 ≤ (F.card:ℝ))
    (hsmall : (1/Y)*(2*e^2)*W ≤ finalDensity J κ d C A θ/(4*cap J κ d*A))
    (hdense : 4*(C/(P:ℝ)*(Z.card:ℝ)^2 + ε^2*W*Z.card) < finalDensity J κ d C A θ * Y^2)
    (hD : 1 ≤ D) (hM : 0 ≤ M) (hf : ∀ x, Along (f x) d)
    (hmatch : Matches F Δ f d D) (hends : Ends F fun x => Level (f x) (d+1) D M) :
    ∃ G ⊆ F, finalDensity J κ d C A θ*Y*(Q.card:ℝ)^2 ≤ (G.card:ℝ) ∧
      ∃ a, Ends G fun x => Flat (f x) d D (cost J D (L/η) M d) a := by
  obtain ⟨Ω,I,_,_,ν,U,_⟩ := hj
  exact Flatten.flatten hY U hc hA hZ hq hF hθ hcard hsmall (div_pos hL hη).le
    (hd.noSlope hp hδ hδ' hρ hρ' hT hP hL hη ht hl hr hY hq hdense)
    hD hM hf hmatch hends

end SarnakK.PrimeTransfer.ArchPeriod
