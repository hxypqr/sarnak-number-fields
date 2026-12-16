module

public import SarnakK.DetectKRankInduction

/-! # Many simultaneous return times imply large Fejér energy -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators

open Central Periodic OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)

open Lifting Lifting.Interpolation
variable {L j d B q : ℕ} {f : 𝓞 K → ℝ}

open AddCircle Vertical
open scoped ComplexConjugate

variable {M H W : ℕ} {ε : ℝ}


def energy (H : ℕ) (t : ℝ) := ‖𝔼 h : Fin H, fourier 1 (((h.val:ℝ)*t:ℝ):𝕋)‖ ^ 2

theorem energy_lower (hH : 0 < H) {x : ℝ} (hx : Near x ε)
    (he : 16*(H:ℝ)*ε ≤ 1) : 1/4 ≤ energy H x := by
  let _ : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  let g := fun h : Fin H => fourier 1 (((h.val:ℝ)*x:ℝ):𝕋)
  have h (i : Fin H) : ‖g i - 1‖ ≤ 1/2 := by
    obtain ⟨n,hn⟩ := hx.nat i.val
    have hn' : ((n:ℝ):𝕋) = 0 := (coe_eq_zero_iff _).mpr ⟨n,by rw [zsmul_eq_mul,mul_one]⟩
    have h' := phase_lip ((i.val:ℝ)*x-n)
    rw [coe_sub,hn', sub_zero] at h'
    refine h'.trans ((mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 8)).trans ?_)
    have hε := (abs_nonneg _).trans (Classical.choose_spec hx)
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr i.isLt.le) hε]
  have hb : ‖(𝔼 i, g i) - 1‖ ≤ 1/2 := by
    rw [← Fintype.expect_const (ι := Fin H) (1:ℂ),← Finset.expect_sub_distrib]
    exact Periodic.avg_norm _ h
  have h₁ := norm_le_norm_sub_add (1:ℂ) (𝔼 i, g i)
  rw [norm_sub_rev,norm_one] at h₁
  have hh : 1/2 ≤ ‖𝔼 i, g i‖ := by linarith
  exact (show (1:ℝ)/4 = (1/2)^2 by norm_num).le.trans (by unfold energy; exact pow_le_pow_left₀ (by norm_num) hh 2)

variable {Z : Type} [Fintype Z] [Nonempty Z]

def Dense (M : ℕ) (p : Z → Prop) :=
  Fintype.card Z ≤ M * (Finset.univ.filter p).card

theorem Dense.energy {g : Z → ℝ} (hg : Dense M (fun z => Near (g z) ε))
    (hM : 0 < M) (hH : 0 < H) (he : 16*(H:ℝ)*ε ≤ 1) :
    (4*(M:ℝ))⁻¹ ≤ 𝔼 z, Weyl.energy H (g z) := by
  let A := Finset.univ.filter fun z => Near (g z) ε
  have ha : (Fintype.card Z:ℝ) ≤ M * (A.card:ℝ) := by exact_mod_cast (show Fintype.card Z ≤ M*A.card from hg)
  rw [Fintype.expect_eq_sum_div_card,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ M * (A.card:ℝ) := ha
    _ = (∑ _z ∈ A,(1:ℝ)/4)*(4*M) := by simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (Finset.sum_le_sum (s := A) (f := fun _ => (1:ℝ)/4)
        (g := fun z => Weyl.energy H (g z))
        (fun z hz => energy_lower hH (Finset.mem_filter.mp hz).2 he)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

end SarnakK.PrimeTransfer.MarkWave.Weyl
