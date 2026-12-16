module

public import SarnakK.MixedKVertex
public import SarnakK.MixedKMatch
public import SarnakK.PlaneKError
public import SarnakK.RowSignPolyPair

/-!
# Two-step comparisons extend to fixed logarithmic balls

Recover a polynomial expression for the left factor of each edge,
enlarge its bounds and transfer to the two endpoint charts.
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


open Flatten SimLift OrdinaryLaw TwoStep ColourMatrix MarkGraph
open scoped ContDiff

theorem enlarge_pair (e : Coordinates K) (s : ℕ) (ρ : ℝ) (hr : 1 ≤ ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {q x : 𝓞 K}, q ≠ 0 → ∀ {H B : ℝ}, 0 < H → 0 ≤ B →
    ∀ {r : ℕ} {F : (J → ℝ) → (Fin r → ℝ) × ℝ}, PolyPair s F →
    Small {t | ‖timeMul e q t-rawTime e x‖ ≤ H} B F →
    ∀ t, ‖timeMul e q t-rawTime e x‖ ≤ ρ*H → ‖F t‖ ≤ C*B := by
  obtain ⟨A,ha,h⟩ := enlarge_time_bound e s
  refine ⟨max 1 (A*ρ^s),le_max_left _ _,?_⟩
  intro q x hq H B hH hB r F hf hsmall t ht
  have hb (f : (J → ℝ) → ℝ) (hd : PolyFn s f)
      (hb : ∀ u, ‖timeMul e q u-rawTime e x‖ ≤ H → |f u| ≤ B) :
      |f t| ≤ max 1 (A*ρ^s)*B := by
    obtain ⟨P,hp,he⟩ := hd
    rw [he]
    refine (h hq hH hB P hp (fun u hu => by rw [← he]; exact hb u hu) ρ hr t ht).trans ?_
    rw [mul_right_comm A]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hB
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  refine ⟨?_,hb _ hf.2 (fun u hu => (hsmall u hu).2)⟩
  have hh := zero_le_one.trans (le_max_left 1 (A*ρ^s))
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hh hB)).mpr ?_
  intro i
  rw [Real.norm_eq_abs]
  apply hb _ (hf.1 i)
  intro u hu
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans (hsmall u hu).1

def RowChart {e : Coordinates K} {r : ℕ} (A : Stage e r) (W : Fin r → J → ℝ)
    (S : Finset (𝓞 K)) (T U M : ℝ) : Prop :=
  ∀ x ∈ S, ∀ u, ‖u‖ ≤ U → ‖(A.g x (chartTime e x T u)).1 - action W u‖ ≤ M

set_option maxHeartbeats 1800000 in
theorem mixed_chart_error (e : Coordinates K) (P : BallSupply K) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (r s l : ℕ) :
    let U := ((l:ℝ)+3)^2
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {X C θ : ℝ} {H u N : ℕ}, 0 < X → 0 < H →
      16*L*R ≤ X/H → 2*U ≤ X/H →
      ∀ {Z S : Finset (𝓞 K)} {E G : Arcs Z (P.T (2^u))} {F : ↥Z → 𝓞 K → ℂ},
        Rich Z (P.T (2^u)) E F H (2^u) N L X R C θ → G ⊆ E →
      ∀ {A : Stage e r} {W : EdgeBook e r Z (P.T (2^u))}
        {z : 𝓞 K → MvPolynomial J ℝ} {H₀ B M : ℝ} {V₀ : Fin r → J → ℝ},
        A.h = H → A.d = s → Model A S z H₀ → LocalBook W.constantRight A G B →
        C₀*B ≤ M → Ends G (fun x => x.val ∈ S) →
        let T := X/H
        RowChart A V₀ S T (16*L*R+U) M →
        BallCompared G A.law V₀ (chartModel A S T) (logDisplacement T) l M := by
  intro U
  let ρ := chartRadius e L U
  obtain ⟨C₀,hC,henl⟩ := enlarge_pair e (s+s) ρ (le_max_left _ _)
  refine ⟨C₀,hC,?_⟩
  intro X C θ H u N hX hH hroom hU Z S E G F rich hG A W z H₀ B M V₀ hh hs hm hb hM hend T
    hrow a ha
  obtain ⟨hx,hy⟩ := hend a ha
  obtain ⟨hδ,he⟩ := rich_translation e hL hX hR hH rich hroom (hG ha)
  let Δ := logDisplacement T a
  have hq : a.1.2.val ≠ 0 := fun hz => (P.bounds _ _ a.1.2.property).1.ne_zero (by simp [hz])
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hp := PolyPair.solve A.law.B (hm.pair hx _) (hm.pair hy _)
    (PolyPair.right (hb.degree a ha)) (hb.compare a ha)
  rw [hs] at hp
  have hb' := hb.small a ha
  unfold Stage.window at hb'
  rw [hh] at hb'
  let c := (Int.castRingHom ℝ) ((W.D a).coeff 0)
  refine ⟨W.u a,c,?_⟩
  intro v hv
  let t := (timeMulEquiv e hq).symm (chartTime e a.1.1.val T v)
  have ht : timeMul e a.1.2.val t = chartTime e a.1.1.val T v :=
    (timeMulEquiv e hq).apply_symm_apply _
  have ht' : timeMul e a.2.2.val t = chartTime e a.2.1.val T (v-Δ) := by
    apply timeMul_injective e hq
    rw [← timeMul_mul, mul_comm a.1.2.val,timeMul_mul,ht,show v-Δ = -Δ+v by abel]
    exact he v
  have hb₀ := zero_le_one.trans hb.one
  have hv' : ‖v-Δ‖ ≤ 16*L*R+U := by
    rw [norm_sub_rev]
    exact (norm_sub_le _ _).trans (add_le_add hδ hv)
  have hE := (henl hq hH' hb₀ hp hb' t
    (by rw [ht]; exact chartTime_mem e hH' hX hL hU (rich.centre a.1.1.property) hv)).trans hM
  unfold Controlled
  rw [chartModel_eq hx,chartModel_eq hy]
  refine ⟨hrow _ hx v (hv.trans (le_add_of_nonneg_left (by positivity))),
    hrow _ hy _ hv',W.E a t,hE,?_⟩
  have hcmp := hb.compare a ha t
  simp only [Function.comp_apply,ht,ht',EdgeBook.constantRight,TwoStep.right,
    intEval,MvPolynomial.eval₂Hom_C] at hcmp
  exact hcmp

end SarnakK.PrimeTransfer.ArchPeriod
