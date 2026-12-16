module

public import SarnakK.RaisingBridgeSlices

/-!
# Reduction of the upper fit to a one-block approximation theorem

The directional approximation problem has unit cost and normalized
mean-square error. It concerns arbitrary words on one box, with a
separate dictionary restriction on each residue slice. In particular
the observation and the number of blocks are absent from its statement.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped Classical NumberField

variable {D V : Type} [Fintype D] [Fintype V] {R : D → Type}

def DirectionalApproximation (q : ∀ d, V → R d) (w : D → ℝ)
    (U : ∀ d r, Set (Slice q d r → ℂ)) (B : Set (V → ℂ)) (t : ℝ) : Prop :=
  ∀ f : D → V → ℂ, (∀ d r, WaveCost (U d r) 1 (sliceWord q d r (f d))) →
    ∃ a, WaveCost B 1 a ∧
      ∑ v, ‖a v - (∑ d, w d • f d) v‖ ^ 2 ≤ t * Fintype.card V

theorem DirectionalApproximation.rescale {q : ∀ d, V → R d} {w : D → ℝ}
    {U : ∀ d r, Set (Slice q d r → ℂ)} {B : Set (V → ℂ)} {t H : ℝ}
    (ha : DirectionalApproximation q w U B t) (hH : 0 < H)
    (f : D → V → ℂ) (hf : ∀ d r, WaveCost (U d r) H (sliceWord q d r (f d))) :
    ∃ a, WaveCost B H a ∧
      ∑ v, ‖a v - (∑ d, w d • f d) v‖ ^ 2 ≤ (H^2 * t) * Fintype.card V := by
  let f' (d : D) := H⁻¹ • f d
  have h' (d : D) (r : R d) : WaveCost (U d r) 1 (sliceWord q d r (f' d)) := by
    have h := (hf d r).scale H⁻¹
    rw [abs_of_pos (inv_pos.mpr hH),inv_mul_cancel₀ hH.ne'] at h
    exact h
  obtain ⟨a,hc,he⟩ := ha f' h'
  refine ⟨H • a,by simpa [abs_of_pos hH] using hc.scale H,?_⟩
  have hsum : H • (∑ d, w d • f' d) = ∑ d, w d • f d := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_comm H,show f' d = H⁻¹ • f d from rfl,← mul_smul H H⁻¹,mul_inv_cancel₀ hH.ne',one_smul]
  rw [← hsum,mul_assoc (H^2)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (sq_nonneg H))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

variable {K : Type} [Field K] [NumberField K] {X O : Type} [Fintype X]
    {P : Finset (𝓞 K)} {R' L : ↥P → Type} [∀ d, Fintype (R' d)] [∀ d, Fintype (L d)]
    (F : LabelData X R' L) {s δ H M t e : ℝ} (G : HarmonicGrid K V F.p s δ)
    (W : RowWords V R' L H) {Y : Set (𝓞 K → ℂ)} (S : AtomWindow Y M) (o : X → O)

theorem gridFit_of_directional [Nonempty V] (hw : ∀ d, F.w d = primeWeight P d.val)
    (hS : ∀ x v, G.site x v ∈ S.sites) (hH : 0 < H) (hu : F.u = uniformResidue R')
    (U : ∀ d r, Set (Slice W.q d r → ℂ)) (B : Set (V → ℂ))
    (hY : G.atoms (fun _ => B) ⊆ Y)
    (hc : ∀ d r j, WaveCost (U d r) H (sliceWord W.q d r (W.decode d (r,j))))
    (ha : DirectionalApproximation W.q F.w U B t) (ht : (1+δ) * s * (H^2 * t) ≤ e^2) :
    Nonempty (GridFit F G W S o e) := by
  refine gridFit_of_local F G W S o hw hS hH B hY ht fun x => ?_
  exact ha.rescale hH (W.mean F o x) (W.slice_cost F o hu U hc x)

end SarnakK.PrimeTransfer
