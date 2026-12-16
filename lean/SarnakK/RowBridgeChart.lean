module

public import SarnakK.RowBridgeControl
public import SarnakK.RowBridgeSection
public import SarnakK.LawEntropyReindex

/-!
# Interior and boundary hits fit in the preceding window
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

open Metric PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)

variable {a d p : 𝓞 K} {r s δ C : ℝ} {L F : ℕ} {A B : EntropyWindow e R U}

set_option maxHeartbeats 1400000 in
theorem WindowShape.cover (h : WindowShape e A a r L)
    (h' : WindowShape e B (a*p) s F)
    {m : Ideal (𝓞 K)} (hd : d ≠ 0) (hg : Ideal.span {d} = m)
    (hc : MultiplierControl e d p δ) (hδ : 0 ≤ δ)
    (hC : 0 ≤ C) (ha : ∀ t : E, ‖t‖ ≤ C * ‖timeMul e a t‖)
    (hl : δ * ((F : ℝ)+1) + C ≤ (L : ℝ)-1) :
    Nonempty (RowCover m d B.site A.site) := by
  obtain ⟨f⟩ := short_section e hd hg
  have cover (i : B.V) : ∃ j, B.site i =
      f.rep (Ideal.Quotient.mk m (B.site i)) + d*A.site j := by
    obtain ⟨x,hx⟩ := f.divide (B.site i)
    obtain ⟨y,hy,hy'⟩ := h'.outer i
    obtain ⟨t,ht,ht'⟩ := f.small (Ideal.Quotient.mk m (B.site i))
    obtain ⟨v,hv⟩ := (timeMulEquiv e h.nonzero).surjective (rawTime e x)
    obtain ⟨u,hu⟩ := (timeMulEquiv e h.nonzero).surjective t
    change timeMul e a v = rawTime e x at hv
    change timeMul e a u = t at hu
    have he : timeMul e d (u+v) = timeMul e p y := by
      apply timeMul_injective e h.nonzero
      rw [timeMul_commute e a d,map_add,hu,hv,map_add,ht',timeMul_raw,← map_add,← hx,
        ← hy',timeMul_mul]
    have hu₁ : ‖u‖ ≤ C := by
      rw [← mul_one C]
      exact (ha u).trans (mul_le_mul_of_nonneg_left ((congrArg norm hu).trans_le ht) hC)
    have hv₁ : ‖v‖ ≤ (L : ℝ)-1 := by
      calc
        _ = ‖(u+v) - u‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖u+v‖ + ‖u‖ := norm_sub_le _ _
        _ ≤ _ := (add_le_add ((hc.pull hd he).trans
          (mul_le_mul_of_nonneg_left hy hδ)) hu₁).trans hl
    obtain ⟨j,hj⟩ := h.inner x v hv₁ hv
    exact ⟨j,by rw [hj]; exact hx⟩
  choose index hindex using cover
  exact ⟨⟨hd,hg,f.rep,f.residue,index,hindex⟩⟩

end SarnakK.OrdinaryLaw
