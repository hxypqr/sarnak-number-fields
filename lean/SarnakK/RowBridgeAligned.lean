module

public import SarnakK.RowBridgeJoint

/-!
# Conditioning on an arbitrary aligned residue

The aligned residue may be coarser than the public residue used
to choose the envelope. The integral has the original window mass.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory RecordFit
open scoped Classical BigOperators BoundedContinuousFunction

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
    {I : Type} [Fintype I] [DecidableEq I]
    {q : Ideal (𝓞 K)} [Fintype (𝓞 K ⧸ q)]
    {p : I → Ideal (𝓞 K)} [∀ i, Fintype (𝓞 K ⧸ p i)]

def alignedRead (e : Coordinates K) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (a : 𝓞 K ⧸ m)
    (F : Y → ℝ) (y : Y) : ℝ :=
  (Ideal.absNorm m : ℝ) * (if readIdeal e m hm y.2 = a then F y else 0)

set_option maxHeartbeats 1000000 in
theorem TimedSamples.public_upper (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (hq : q ≠ ⊥) (hn : ∀ i, p i ≠ ⊥) (hc : ∀ i, IsCoprime q (p i))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hle : q ≤ m) (a : 𝓞 K ⧸ m)
    (g : (𝓞 K ⧸ q) → (∀ i, 𝓞 K ⧸ p i) → ℝ) {C : ℝ}
    (hg : ∀ b, Ideal.Quotient.factor hle b = a → (𝔼 z, g b z) ≤ C)
    (F : Y → ℝ) (hi : Integrable (alignedRead e hm a F) μ)
    (hu : ∀ᵐ y ∂μ, readIdeal e m hm y.2 = a →
      F y ≤ g (readIdeal e q hq y.2) (readRows e p hn y)) :
    (∫ y, alignedRead e hm a F y ∂μ) ≤ μ.real Set.univ * C := by
  let _ := @Fintype.ofFinite (𝓞 K ⧸ m)
    ((Ideal.absNorm_ne_zero_iff m).mp (Ideal.absNorm_eq_zero_iff.not.mpr hm))
  let M := (Ideal.absNorm m : ℝ)
  have hM : 0 < M := by unfold M; rw [← ideal_quotient_card]; positivity
  let G (b : 𝓞 K ⧸ q) (z : ∀ i, 𝓞 K ⧸ p i) :=
    M * (if Ideal.Quotient.factor hle b = a then g b z else 0)
  have hb : (𝔼 b, 𝔼 z, G b z) ≤ C := by
    calc
      _ ≤ 𝔼 b, if Ideal.Quotient.factor hle b = a then M * C else 0 := by
        refine Finset.expect_le_expect fun b _ => ?_
        by_cases he : Ideal.Quotient.factor hle b = a
        · simp only [G,ite_eq_left he,← Finset.mul_expect]
          exact mul_le_mul_of_nonneg_left (hg b he) hM.le
        · simp [G,he]
      _ = 𝔼 c, if c = a then M * C else 0 :=
        uniform_factor_mean _ (Ideal.Quotient.factor_surjective hle)
          (fun c => if c = a then M * C else 0)
      _ = C := by
        rw [Fintype.expect_eq_sum_div_card,Fintype.sum_ite_eq' a (fun _ => M * C),
          ideal_quotient_card]
        exact mul_div_cancel_left₀ _ hM.ne'
  obtain ⟨hG,he⟩ := h.public_crt hs hq hn hc hp G
  refine le_trans (integral_mono_ae hi hG ?_) (he.trans_le
    (mul_le_mul_of_nonneg_left hb measureReal_nonneg))
  filter_upwards [h.readIdeal_factor hq hm hle,hu] with y hy hf
  change M * (if readIdeal e m hm y.2 = a then F y else 0) ≤ G _ _
  unfold G
  rw [hy]
  apply mul_le_mul_of_nonneg_left _ hM.le
  by_cases ha : readIdeal e m hm y.2 = a
  · simpa only [ite_eq_left ha] using hf ha
  · simp only [ite_eq_right ha,le_refl]

end SarnakK.OrdinaryLaw
