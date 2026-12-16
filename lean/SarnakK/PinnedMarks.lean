module

public import SarnakK.PinResidue
public import SarnakK.TimedMove
public import SarnakK.RowSample

/-!
# Coherent marks after pinning

Every prime label is read at its own rational modulus in a timed
state. Projection from the common quotient is justified almost
everywhere by the sampling law, before the point is shifted.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

theorem TimedSamples.shifted_mark (h : TimedSamples e Ω R l μ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (p : 𝓞 K) (hp : I ≤ Ideal.span {p}) :
    ∀ᵐ y ∂μ, ∀ a : 𝓞 K,
      markBase e p (timedData K (timedShift e a y)) =
        if Quotient.out (readIdeal e I hI y.2) + a ∈ Ideal.span {p} then 1 else 0 := by
  have hJ : Ideal.span {p} ≠ ⊥ := fun hz => hI (bot_unique (hp.trans_eq hz))
  have h0 : p ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr hJ
  filter_upwards [h.readIdeal_factor hI hJ hp] with y hy a
  let z := readIdeal e I hI y.2
  have he : Ideal.Quotient.mk I (Quotient.out z) = z := Quotient.out_eq z
  have ht : Ideal.Quotient.mk (Ideal.span {p}) (Quotient.out z) =
      readIdeal e (Ideal.span {p}) hJ y.2 := by
    rw [← Ideal.Quotient.factor_mk hp,he]
    exact hy
  rw [markBase_timedData e p h0,dividesState]
  change (if readIdeal e (Ideal.span {p}) hJ (shiftState e a y.2) = 0 then (1:ℝ) else 0) = _
  rw [readIdeal_shiftState,← ht,← map_add,Ideal.Quotient.eq_zero_iff_mem]

variable {k : ℕ} (B : RowFrame e k) (n : ℕ)

abbrev rowIdeal : Ideal (𝓞 K) := ⨅ i, principalRow (B.T n) i

theorem rowIdeal_ne : rowIdeal B n ≠ ⊥ := by
  let _ := B.qall n
  exact Ideal.absNorm_eq_zero_iff.not.mp
    ((Ideal.absNorm_ne_zero_iff (rowIdeal B n)).mpr (inferInstance : Finite (B.Period n)))

def pinnedPoint (y : Y) (z : B.Period n) : Y := pin e (rowIdeal B n) (rowIdeal_ne B n) y z

theorem TimedSamples.pinned_marks (h : TimedSamples e Ω R l μ)
    (hs : ∀ a, MeasurePreserving (timedShift e a) μ μ) :
    ∀ᵐ y ∂μ, ∀ (z : B.Period n) (i : ↥(B.T n)) (x : ↥(cube e (B.P n))),
      RowSample.mark B n z i x = (Ideal.absNorm (principalRow (B.T n) i) : ℝ) *
        markBase e i.val (timedData K (timedShift e x.val (pinnedPoint B n y z))) := by
  let _ := B.qall n
  have hi (i : ↥(B.T n)) :=
    h.shifted_mark (rowIdeal B n) (rowIdeal_ne B n) i.val (iInf_le (principalRow (B.T n)) i)
  filter_upwards [pin_ae e _ (rowIdeal_ne B n) hs (ae_all_iff.mpr hi)] with y hy z i x
  unfold pinnedPoint RowSample.mark principalRow
  rw [hy z i x.val,pin_residue]
  rw [mul_ite,mul_one,mul_zero]
  <;> split_ifs <;> first | rfl | contradiction

end SarnakK.OrdinaryLaw
