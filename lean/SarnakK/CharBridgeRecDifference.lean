module

public import SarnakK.CharBridgeRecMultilinear
public import SarnakK.CharBridgeRecPolar

/-! # Extracting top differences from integral near-hits -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Recurrence
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

variable {G : Type} [AddCommGroup G] {j q : ℕ} {ε : ℝ}

/-- Counting origins is unnecessary after this projection. -/
def Contains (E : Finset G) (v : Fin j → G) : Prop :=
  ∃ x, ∀ s : Finset (Fin j), x + ∑ i ∈ s, v i ∈ E

theorem polar_near (M : Tensor G j) (E : Finset G)
    (h : ∀ x ∈ E, Near ((q:ℝ) * M (fun _ => x)) ε)
    (v : Fin j → G) (hv : Contains E v) :
    Near ((q • polarize M) v) (2^j * ε) := by
  obtain ⟨x,hx⟩ := hv
  choose a ha using fun s => h _ (hx s)
  let w (s : Finset (Fin j)) : ℤ := (-1)^s.card
  refine ⟨(-1:ℤ)^j * ∑ s, w s * a s,?_⟩
  rw [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_sum,smul_apply,nsmul_eq_mul]
  simp only [Int.cast_mul,w,Int.cast_pow,Int.cast_neg,Int.cast_one]
  have hh : (-1:ℝ)^j * (-1)^j = 1 := by rw [← mul_pow]; simp
  have he : (q:ℝ) * polarize M v - (-1:ℝ)^j * ∑ s : Finset (Fin j), (-1:ℝ)^s.card * (a s:ℝ) =
      (-1:ℝ)^j * ∑ s : Finset (Fin j), (-1)^s.card *
        (q * M (fun _ => x + ∑ i ∈ s, v i) - a s) := by
    simp only [mul_sub,Finset.sum_sub_distrib,
      mul_left_comm ((-1:ℝ)^_) (q:ℝ),← Finset.mul_sum]
    rw [← polarization]
    linear_combination -(q:ℝ) * polarize M v * hh
  rw [he,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun s _ => ha s)
  simpa [abs_mul,abs_pow,Fintype.card_finset] using hb

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport