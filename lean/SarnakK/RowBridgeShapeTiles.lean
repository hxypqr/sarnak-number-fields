module

public import SarnakK.RowBridgeSection

/-!
# Every lattice site in the inner box occurs in the tiled alphabet
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical BigOperators

open Metric PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)

variable {a : 𝓞 K} {p : Ideal (𝓞 K)} (s : ShortSection e a p) (L : ℕ)

def ShortSection.tile (x : (𝓞 K ⧸ p) × ↥(centredBox e (L : ℝ))) : 𝓞 K :=
  s.rep x.1 + a*x.2.val

theorem ShortSection.tile_injective : Function.Injective (s.tile L) := by
  rintro ⟨z,i⟩ ⟨w,j⟩ h
  change s.rep z + a*i.val = s.rep w + a*j.val at h
  have hzw := congrArg (Ideal.Quotient.mk p) h
  rw [s.recover,s.recover] at hzw
  subst w
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ s.nonzero (add_left_cancel h)))

theorem ShortSection.tile_outer (i) :
    ∃ t : E, ‖t‖ ≤ (L : ℝ) + 1 ∧ timeMul e a t = rawTime e (s.tile L i) := by
  obtain ⟨z,x⟩ := i
  obtain ⟨t,ht,he⟩ := s.small z
  exact ⟨rawTime e x.val+t, (norm_add_le _ _).trans
    (add_le_add ((raw_centred e (Nat.cast_nonneg L) _).mp x.property) ht),
    by rw [map_add,timeMul_raw,he,ShortSection.tile,map_add,add_comm]⟩

theorem ShortSection.tile_inner (x : 𝓞 K) (t : E) (ht : ‖t‖ ≤ (L : ℝ) - 1)
    (he : timeMul e a t = rawTime e x) : ∃ i, s.tile L i = x := by
  obtain ⟨j,hj⟩ := s.divide x
  obtain ⟨u,hu,hrep⟩ := s.small (Ideal.Quotient.mk p x)
  have hi : rawTime e j = t - u := by
    apply timeMul_injective e s.nonzero
    rw [timeMul_raw,map_sub,he,hrep,← map_sub,show x - s.rep (Ideal.Quotient.mk p x) = a*j
      from sub_eq_of_eq_add' hj]
  have hm : j ∈ centredBox e (L : ℝ) := by
    rw [raw_centred e (Nat.cast_nonneg L),hi]
    exact (norm_sub_le _ _).trans (by linarith)
  exact ⟨(Ideal.Quotient.mk p x,⟨j,hm⟩),hj.symm⟩

end SarnakK.OrdinaryLaw
