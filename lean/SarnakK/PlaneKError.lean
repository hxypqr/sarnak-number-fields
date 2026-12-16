module

public import SarnakK.PlaneKBook
public import SarnakK.PlaneKRoom

/-!
# Uniform scalar error in logarithmic coordinates on each retained edge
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


open SimLift OrdinaryLaw MarkGraph

set_option maxHeartbeats 1800000 in
theorem scalar_chart_error (e : Coordinates K) (P : BallSupply K)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (U : ℝ) (s : ℕ) :
    ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∀ {X C θ : ℝ} {H u N : ℕ}, 0 < X → 0 < H →
      16*L*R ≤ X/H → 2*U ≤ X/H →
      ∀ {Z S : Finset (𝓞 K)} {E G : Arcs Z (P.T (2^u))} {F : ↥Z → 𝓞 K → ℂ},
        Rich Z (P.T (2^u)) E F H (2^u) N L X R C θ → G ⊆ E →
      ∀ {A : Stage e 0} {W : EdgeBook e 0 Z (P.T (2^u))}
        {V₀ : 𝓞 K → MvPolynomial J ℝ} {H₀ B : ℝ},
        A.h = H → A.d = s → Model A S V₀ H₀ → LocalBook W.constantRight A G B →
      ∀ a ∈ G, a.1.1.val ∈ S → a.2.1.val ∈ S →
        let T := X/H
        let Δ := logDisplacement T a
        ‖Δ‖ ≤ 16*L*R ∧ ∃ c : ℝ, ∀ v, ‖v‖ ≤ U →
          |liftedPhase e a.1.1.val T (V₀ a.1.1.val) v -
            liftedPhase e a.2.1.val T (V₀ a.2.1.val) (-Δ+v) - c| ≤ C₀*B := by
  obtain ⟨K₀,hk,henlarge⟩ := enlarge_time_bound e s
  let r := chartRadius e L U
  have hr : 1 ≤ r := le_max_left _ _
  refine ⟨max 2 (2*Real.pi*K₀*r^s),le_max_left _ _,?_⟩
  intro X C θ H u N hX hH hroom hU Z S E G F h hG A W V₀ H₀ B hah had hm hb a ha hx hy T Δ
  obtain ⟨hδ,he⟩ := rich_translation e hL hX hR hH h hroom (hG ha)
  obtain ⟨Q,c,hd,hQ,hb'⟩ := scalar_book_error hm hb ha hx hy
  have hq : a.1.2.val ≠ 0 := fun hz => (P.bounds _ _ a.1.2.property).1.ne_zero (by simp [hz])
  have hB := zero_le_one.trans hb.one
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  rw [had] at hd
  rw [hah] at hb'
  refine ⟨hδ,2*Real.pi*c,?_⟩
  intro v hv
  let t := (timeMulEquiv e hq).symm (chartTime e a.1.1.val T v)
  have ht : timeMul e a.1.2.val t = chartTime e a.1.1.val T v :=
    (timeMulEquiv e hq).apply_symm_apply _
  have ht' : timeMul e a.2.2.val t = chartTime e a.2.1.val T (-Δ+v) := by
    apply timeMul_injective e hq
    rw [← timeMul_mul, mul_comm a.1.2.val,timeMul_mul,ht]
    exact he v
  have hu := henlarge hq hH' hB Q hd hb' r hr t
    (by rw [ht]; exact chartTime_mem e hH' hX hL hU (h.centre a.1.1.property) hv)
  have hv' := hQ t
  rw [ht,ht'] at hv'
  rw [liftedPhase,liftedPhase,← mul_sub,← mul_sub,← hv',abs_mul,abs_of_pos
    (by positivity : 0 < 2*Real.pi)]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring : 2*Real.pi*(K₀*B*r^s) = 2*Real.pi*K₀*r^s*B))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)

end SarnakK.PrimeTransfer.ArchPeriod
