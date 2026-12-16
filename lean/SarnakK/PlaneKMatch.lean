module

public import SarnakK.PlaneKError
public import SarnakK.PlaneKCompare

/-!
# Matching jets supplied by a corrected scalar book

A single universal constant multiplies the original local error. The
order of differentiation, window shape and annulus width are fixed.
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


open SimLift OrdinaryLaw MarkGraph Flatten

set_option maxHeartbeats 1800000 in
theorem scalar_matches (e : Coordinates K) (P : BallSupply K)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (s d : ℕ) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ {X C θ : ℝ} {H u N : ℕ}, 0 < X → 0 < H → A₀ ≤ X/H →
      ∀ {Z S : Finset (𝓞 K)} {E G : Arcs Z (P.T (2^u))} {F : ↥Z → 𝓞 K → ℂ},
        Rich Z (P.T (2^u)) E F H (2^u) N L X R C θ → G ⊆ E →
      ∀ {A : Stage e 0} {W : EdgeBook e 0 Z (P.T (2^u))}
        {V₀ : 𝓞 K → MvPolynomial J ℝ} {H₀ B M : ℝ},
        A.h = H → A.d = s → Model A S V₀ H₀ → LocalBook W.constantRight A G B →
        A₀*B ≤ M → Ends G (fun z => z.val ∈ S) →
        let T := X/H
        let Ψ := fun z : ↥Z => liftedJet e z.val T (V₀ z.val)
        (Ends G fun z => Level (Ψ z) (d+1) T 1) →
        Matches G (logDisplacement T) Ψ d M := by
  let U := ((d:ℝ)+2)^2
  obtain ⟨C₀,hC,herror⟩ := scalar_chart_error e P hL hR U s
  let A₀ := max 1 (max (16*L*R+2*U) (jetCost J (d+2)*C₀))
  have ha : 1 ≤ A₀ := le_max_left _ _
  refine ⟨A₀,ha,?_⟩
  intro X C θ H u N hX hH hT Z S E G F hr hG A W V₀ H₀ B M hah had hm hb hM hs T Ψ htop a ha'
  have hu : 0 ≤ U := sq_nonneg _
  have h₁ : 16*L*R+2*U ≤ A₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₂ := h₁.trans hT
  have h₃ : jetCost J (d+2)*C₀ ≤ A₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hb' := hb.one
  have hb₀ := zero_le_one.trans hb'
  have h₄ := le_mul_of_one_le_right (zero_le_one.trans ha) hb'
  obtain ⟨hδ,c,hc⟩ := herror hX hH (by linarith) (by linarith [show 0 < 16*L*R by positivity])
    hr hG hah had hm hb a ha' (hs _ ha').1 (hs _ ha').2
  refine ⟨hδ.trans (by linarith),?_⟩
  have hh := compare_gradients (liftedPhase_smooth ..) (liftedPhase_smooth ..)
    (show 2 ≤ C₀*B from hC.trans (le_mul_of_one_le_right (by linarith) hb'))
    (by rw [norm_neg]; change _ + U ≤ X/H; linarith) hc
    (htop _ ha').1 (htop _ ha').2
  intro i n hn α
  refine (hh i n hn α).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₃ hb₀).trans hM

end SarnakK.PrimeTransfer.ArchPeriod
