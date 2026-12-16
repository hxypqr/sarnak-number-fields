module

public import SarnakK.MixedKResonance

/-!
# A quantitative mixed central obstruction

A single normalized row suffices. The hypotheses use the graph's
modulation bound, the size of the smooth defects, and the two
frequency cutoffs. In particular the conclusion does not require
a separate joint box distribution hypothesis.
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

theorem Displaced.resonance_bound (hd : R.Displaced F Δ T B)
    (hp : R.PacketBound E Y C W δ ρ ε) (hF : F ⊆ E)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2)
    (hT : 0 < T) (hP : 0 < P)
    (ht : (dK:ℝ)*((P*(2*Real.pi*T*‖u‖+R.rounding))*(2*δ)) ≤ 1/4)
    (hl : 16/ρ + R.rounding < 2*Real.pi*T*‖u‖)
    (hη : P*(2*Real.pi*η+(dK:ℝ)*(R.rounding*(B/T))) ≤ 1/2)
    (b : ↥Z → ℝ)
    (hb : ∀ e ∈ F, ∃ k : ℤ, |b e.1.1 - b e.2.1 + pair u (Δ e) - k| ≤ η) :
    Y/(Q.card:ℝ)^2 * (F.card:ℝ) ≤ 4*(C/(P:ℝ)*(Z.card:ℝ)^2 + ε^2*W*Z.card) := by
  obtain ⟨a,χ,ha,hχ⟩ := R.torus_row_character ((2*Real.pi*T) • u)
  have hrow : HasRow χ a := hχ
  have hr : ‖(2*Real.pi*T) • u - a‖ ≤ R.rounding := by
    apply (pi_norm_le_iff_of_nonneg R.rounding_pos.le).mpr
    intro j
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact ha j
  have hu := norm_sub_norm_le ((2*Real.pi*T) • u) a
  have hv := norm_sub_norm_le a ((2*Real.pi*T) • u)
  rw [norm_sub_rev] at hv
  rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*Real.pi*T)] at hu hv
  have hx : ‖a‖ ≤ 2*Real.pi*T*‖u‖+R.rounding := by linarith only [hv,hr]
  refine hp.harmonics hrow hδ hδ' hρ hρ' hP ?_ (by linarith only [hu,hr,hl]) hη hF
    (vertexPhase χ b) (hd.aligned hrow hr b hb)
  apply le_trans _ ht
  gcongr

variable {κ : Type} [Fintype κ] {M : κ → Fin (Module.finrank ℚ K) → ℝ}
    {b : κ → ℝ} {m H : ℕ} {D : ℝ} {t : ↥Z → ℝ}

theorem Displaced.slab_bound (hd : R.Displaced F Δ T B)
    (hp : R.PacketBound E Y C W δ ρ ε) (hF : F ⊆ E)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2)
    (hT : 0 < T) (hP : 0 < P) (hm : 2 ≤ m) (hh : 0 < H)
    (hslab : Slab F M Δ (fun e => t e.1.1 - t e.2.1) a b D η)
    (hnorm : max ‖a‖ ‖b‖ = 1)
    (hsep : separated M (m*H^Fintype.card κ))
    (ht : (dK:ℝ)*((P*(2*Real.pi*T*upper κ (m*H^Fintype.card κ) ‖M‖ + R.rounding))*
      (2*δ)) ≤ 1/4)
    (hl : 16/ρ + R.rounding < 2*Real.pi*T*m)
    (hη : P*(2*Real.pi*loss κ (m*H^Fintype.card κ) H D η+
      (dK:ℝ)*(R.rounding*(B/T))) ≤ 1/2) :
    Y/(Q.card:ℝ)^2 * (F.card:ℝ) ≤ 4*(C/(P:ℝ)*(Z.card:ℝ)^2 + ε^2*W*Z.card) := by
  obtain ⟨n,_,_,w,hw,hw',he⟩ := hslab.resonance hnorm hm hh hsep
  refine hd.resonance_bound (u:=w) hp hF hδ hδ' hρ hρ' hT hP ?_ ?_ hη
    (fun x => n*t x) ?_
  · apply le_trans _ ht
    gcongr
  · exact hl.trans_le (mul_le_mul_of_nonneg_left hw (by positivity))
  intro e he'
  rw [← mul_sub]
  exact he e he'

/-- The small integral relation is obtained on the original horizontal row map. -/
theorem Displaced.obstruction (hd : R.Displaced F Δ T B)
    (hp : R.PacketBound E Y C W δ ρ ε) (hF : F ⊆ E)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2)
    (hT : 0 < T) (hP : 0 < P) (hm : 2 ≤ m) (hh : 0 < H)
    (hslab : Slab F M Δ (fun e => t e.1.1 - t e.2.1) a b D η)
    (hnorm : max ‖a‖ ‖b‖ = 1)
    (ht : (dK:ℝ)*((P*(2*Real.pi*T*upper κ (m*H^Fintype.card κ) ‖M‖ + R.rounding))*
      (2*δ)) ≤ 1/4)
    (hl : 16/ρ + R.rounding < 2*Real.pi*T*m)
    (hη : P*(2*Real.pi*loss κ (m*H^Fintype.card κ) H D η+
      (dK:ℝ)*(R.rounding*(B/T))) ≤ 1/2)
    (hdense : 4*(C/(P:ℝ)*(Z.card:ℝ)^2 + ε^2*W*Z.card) < Y/(Q.card:ℝ)^2 * (F.card:ℝ)) :
    let N := m*H^Fintype.card κ
    ∃ k : κ → ℤ, k ≠ 0 ∧ (∀ i, |(k i:ℝ)| ≤ N+1) ∧ ‖transposed M k‖ < 2*(N:ℝ) := by
  intro N
  by_contra! hn
  exact hdense.not_ge (hd.slab_bound hp hF hδ hδ' hρ hρ' hT hP hm hh hslab hnorm hn ht hl hη)

end SarnakK.PrimeTransfer.ArchPeriod
