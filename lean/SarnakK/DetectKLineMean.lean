module

public import SarnakK.DetectKLineProgression

/-! # Extracting a dense family of long correlated lines -/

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

variable {D : ℕ} {g : 𝓞 K → ℝ}


variable {N R : ℕ} {x v : 𝓞 K}


def lineMean (N : ℕ) (F : 𝓞 K → ℂ) (x v : 𝓞 K) :=
  𝔼 n : Fin N, F (x+n.val • v)

theorem line_error (e : Coordinates K) (F : 𝓞 K → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (hl : 0 < L) (hr : 0 < R) (hn : 0 < N) :
    ‖mean e L (fun x => mean e R (lineMean N F x)) - mean e L F‖ ≤
      (N:ℝ)*(dK*(R*2:ℝ))/L := by
  let _ : Nonempty (Fin R) := ⟨⟨0,hr⟩⟩
  unfold mean
  rw [Finset.expect_comm,← Fintype.expect_const (ι := Fin dK → Fin R)
    (𝔼 z : Fin dK → Fin L, F (e.symm (gridPoint z))),← Finset.expect_sub_distrib]
  apply Periodic.avg_norm
  intro w
  let v := e.symm (gridPoint w)
  have hc : (∑ i, (e v i).natAbs*2) ≤ dK*(R*2) := by
    rw [show dK*(R*2) = ∑ _ : Fin dK, R*2 by simp]
    apply Finset.sum_le_sum
    intro i _
    unfold v
    rw [e.apply_symm_apply,gridPoint]
    omega
  unfold lineMean
  rw [Finset.expect_comm]
  refine (shifted_error hn hl (translation e v) hF).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)

def GoodLines (e : Coordinates K) (L R N M : ℕ) (F : 𝓞 K → ℂ) :=
  Dense M fun z : Fin dK → Fin L =>
    Dense M fun w : Fin dK → Fin R =>
      (M:ℝ)⁻¹ ≤ ‖lineMean N F (e.symm (gridPoint z)) (e.symm (gridPoint w))‖

theorem good_lines (e : Coordinates K) (F : 𝓞 K → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (hl : 0 < L) (hr : 0 < R) (hn : 0 < N) (hb : 0 < B)
    (hL : 4*B*dK*(N*R) ≤ L) (hh : (B:ℝ)⁻¹ ≤ ‖mean e L F‖) :
    GoodLines e L R N (8*B) F := by
  let _ : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let _ : Nonempty (Fin R) := ⟨⟨0,hr⟩⟩
  let _ : Nonempty (Fin L) := ⟨⟨0,hl⟩⟩
  let G := fun x => mean e R (lineMean N F x)
  have hg (x v : 𝓞 K) : ‖lineMean N F x v‖ ≤ 1 := Periodic.avg_norm _ fun _ => hF _
  have hu : ‖mean e L G-mean e L F‖ ≤ 1/(2*(B:ℝ)) := by
    refine (line_error e F hF hl hr hn).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    convert (by exact_mod_cast hL : 4*(B:ℝ)*dK*(N*R:ℝ) ≤ L) using 1
    ring
  have hw : 2/↑(4*B:ℕ) ≤ ‖mean e L G‖ := by
    have h' := norm_le_norm_sub_add (mean e L F) (mean e L G)
    rw [norm_sub_rev] at h'
    have h : 2/↑(4*B:ℕ) + 1/(2*(B:ℝ)) = (B:ℝ)⁻¹ := by push_cast; field_simp; ring
    linarith
  have ha := Dense.from_mean (F := fun z : Fin dK → Fin L => ‖G (e.symm (gridPoint z))‖)
    (by positivity : 0 < 4*B) (fun _ => Periodic.avg_norm _ (fun _ => hg _ _)) (hw.trans (triangle _))
  refine Dense.mono ha (fun z hz => ?_) (by omega)
  refine Dense.from_mean (by positivity) (fun _ => hg _ _) (le_trans ?_ (triangle _))
  refine le_trans ?_ hz
  push_cast
  exact le_of_eq (by field_simp; ring)

end SarnakK.PrimeTransfer.MarkWave.Weyl
