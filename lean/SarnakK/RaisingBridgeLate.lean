module

public import SarnakK.RaisingBridgeBands
public import SarnakK.RaisingBridgeMeshWords
public import SarnakK.RaisingBridgeParameters

/-!
# Raising on late dyadic windows

The cost factor and harmonic bound are fixed before the tolerance,
the size of the input mixture and the polynomial net exponent. The
only local analytic hypothesis remaining on the upper dictionary is
the directional approximation on one cube.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open OrdinaryLaw

theorem accuracy_parameters {a H R ε : ℝ} (ha : 0 < a) (hH : 0 < H) (hR : 0 < R)
    (he : 0 < ε) :
    ∃ ρ t : ℝ, 0 < ρ ∧ ρ ≤ 4 ∧ 0 < t ∧
      (a*(ρ+2*ρ)*R)^2 ≤ ε^2 ∧ R^2*(H^2*t) ≤ ε^2 := by
  let ρ := min 1 (ε/(3*a*R))
  have hp : 0 < ρ := by unfold ρ; positivity
  have ht := (le_div_iff₀ (by positivity : 0 < 3*a*R)).mp
    (show ρ ≤ ε/(3*a*R) from min_le_right _ _)
  refine ⟨ρ,ε^2/(R^2*H^2),hp,(min_le_left _ _).trans (by norm_num),by positivity,?_,?_⟩
  · exact pow_le_pow_left₀ (by positivity) (by linarith only [ht]) _
  exact le_of_eq (by field_simp)

set_option maxHeartbeats 2400000 in
theorem late_raising (e : Coordinates K) {L a : ℝ}
    (hL : 1 < L) (ha : 1 < a) (ha₂ : a ≤ 2) :
    ∃ c R : ℝ, 1 ≤ c ∧ 0 < R ∧ ∀ {A H ε : ℝ}, 0 < A → c*A ≤ H → 0 < ε →
    ∃ ρ t : ℝ, 0 < ρ ∧ 0 < t ∧ ∀ (k : ℕ) {J B : ℝ}, 0 ≤ J → 0 ≤ B →
    ∀ᶠ i : ℕ in atTop, ∀ {P : Finset (𝓞 K)} {h : ℕ} {Y : ℝ}
      (hh : 0 < h), ((i:ℝ)+1)^7 ≤ h → Real.log h ≤ B*((i:ℝ)+1) →
      ((2^i : ℕ) : ℝ)^(2*dK+1) ≤ Y → PrimeBand P i h a J Y →
      ∀ (U : Set (↥(cube e h) → ℂ)) (V : Set (↥(cube e (2^i*h)) → ℂ)),
      HasSignedCover U h k ρ → (∀ b ∈ U, ∀ v, ‖b v‖ ≤ 1) →
      (∀ b ∈ V, ∀ v, ‖b v‖ ≤ 1) → (∀ v, ∃ b ∈ V, b v ≠ 0) →
      (∀ M : ℝ, 0 < M → RowApproximation e P M hh U V t) →
      ∀ X : 𝓞 K → ℂ, WaveCost (meshWords e L Y h U) A X →
      ∃ X' : 𝓞 K → ℂ, WaveCost (meshWords e (a^3*L) Y (2^i*h) V) H X' ∧
        Nonempty (RoundedLift P X X' ε (H*R)) := by
  obtain ⟨C,C',E,M,c,Z,R,_,hE,hM,hc,hZ,hR,hgeom⟩ := band_geometry e hL ha ha₂
  let b := ((tiles e (M+1)).card : ℝ)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨1+b,R,le_add_of_nonneg_right hb,hR,?_⟩
  intro A H ε hA hH he
  have h₁ : A ≤ H := (le_mul_of_one_le_left hA.le (le_add_of_nonneg_right hb)).trans hH
  have h₂ : b*A ≤ H := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) hA.le).trans hH
  have hH' := hA.trans_le h₁
  obtain ⟨ρ,t,hρ,hρ',ht,hr,ht'⟩ := accuracy_parameters hA hH' hR he
  refine ⟨ρ,t,hρ,ht,?_⟩
  intro k J B hJ hB
  have hparam := table_parameters e k M R (S := C') hB hc.le hZ hJ hE.le hH'.le he hρ
  filter_upwards [hgeom,hparam] with i hg hp
  intro P h Y hh hh' hlog hY hband U V hnet hu hv hv' hapx X hX
  have hn : 1 ≤ ((2^i : ℕ) : ℝ) := by exact_mod_cast (one_le_pow₀ (n := i) (by decide : 1 ≤ (2:ℕ)))
  have hd : 0 < dK := Module.finrank_pos
  have G := hg hh ((pow_le_pow_right₀ hn (by omega : 2 ≤ 2*dK+1)).trans hY) hband
  have hsub := Finset.Subset.trans hband.narrow
    (annulus_widen (zero_lt_one.trans ha) ha₂ (Nat.cast_nonneg _))
  obtain ⟨T,hT,hcard,⟨net⟩⟩ := hnet
  let _ : Nonempty T := ⟨(net.cover 0 (Or.inl rfl)).choose⟩
  obtain ⟨m,θ,B₀,hm,hθ,hlen,hB₀,hB₀',hsamp⟩ := hp hh hh' hlog hcard hband.ne
    hband.prime hsub hband.size hY G.hi.scale_pos.le G.hi.scale_upper
  obtain ⟨iP⟩ := primeAlphabetFintype hband.prime
  rw [← G.lo.words_eq] at hX
  rw [← G.hi.words_eq]
  exact annular_lift G.lo G.hi (G.frame) hband.ne hband.prime hband.comparable hsub
    G.sites G.preimage G.low G.high hM.le hZ (by positivity)
    (fun d => primeWeight_card hband.ne hband.prime hband.comparable d.val d.property)
    hθ net hu hv hv' hA h₁ hB₀ hB₀' hm hρ hρ' hρ.le hlen hr h₂ (hapx M hM)
    ((mul_le_mul_of_nonneg_right G.high (by positivity)).trans ht') hsamp le_rfl hX

end SarnakK.PrimeTransfer
