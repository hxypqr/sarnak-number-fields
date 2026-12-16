module

public import SarnakK.DetectKShiftAverage
public import SarnakK.DetectKPairCount

/-! # A positive proportion of directions with large self-correlation -/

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


open scoped ComplexConjugate

variable {C H L M : ℕ} {x : 𝓞 K} {f : 𝓞 K → ℂ}

def hits (e : Coordinates K) (L H M : ℕ) (f : 𝓞 K → ℂ) (x : 𝓞 K) :=
  (Finset.range H).filter fun k => (16*(M:ℝ)^2)⁻¹ ≤ ‖mean e L (corr f (k • x))‖

private theorem lower (hM : 0 < M) (hH : 0 < H) (hL : 0 < L)
    (hx : Translation e x C) (hf : ∀ t, ‖f t‖ ≤ 1)
    (hb : (H:ℝ)*C/L ≤ (16*(M:ℝ)^2)⁻¹) (hm : (M:ℝ)⁻¹ ≤ ‖mean e L f‖) :
    4 * (16*(M:ℝ)^2)⁻¹ ≤ 𝔼 h : Fin H, 𝔼 k : Fin H, ‖mean e L (cross f x h k)‖ := by
  let _ : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let a := 𝔼 h : Fin H, mean e L fun t => f (t+h.val • x)
  have he := (shifted_error hH hL hx hf).trans hb
  have hw : (M:ℝ)⁻¹ ≤ ‖a‖ + (16*(M:ℝ)^2)⁻¹ := by
    have h := norm_le_norm_sub_add (mean e L f) a
    rw [norm_sub_rev,add_comm] at h
    exact hm.trans (h.trans (add_le_add_right he _))
  have ha : (2*(M:ℝ))⁻¹ ≤ ‖a‖ := by
    have h : (2*(M:ℝ))⁻¹ + (16*(M:ℝ)^2)⁻¹ ≤ (M:ℝ)⁻¹ := by
      have h' : (1:ℝ) ≤ M := by exact_mod_cast hM
      field_simp
      linarith
    linarith
  calc
    4 * (16*(M:ℝ)^2)⁻¹ = ((2*(M:ℝ))⁻¹)^2 := by field_simp; ring
    _ ≤ ‖a‖^2 := by gcongr
    _ ≤ _ := vdc (fun (h : Fin H) (z : Fin dK → Fin L) => f (e.symm (gridPoint z) + h.val • x))

theorem count_hits (hM : 0 < M) (hH : 0 < H) (hL : 0 < L)
    (hx : Translation e x C) (hf : ∀ t, ‖f t‖ ≤ 1)
    (hb : (H:ℝ)*C/L ≤ (16*(M:ℝ)^2)⁻¹) (hm : (M:ℝ)⁻¹ ≤ ‖mean e L f‖) :
    H ≤ 16*M^2*(hits e L H M f x).card := by
  let _ : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let ε := (16*(M:ℝ)^2)⁻¹
  let F := fun h k : Fin H => ‖mean e L (cross f x h k)‖
  have hF (h k : Fin H) : F h k ≤ 1 := by
    apply Periodic.avg_norm
    intro z
    rw [cross,norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hf _)).trans (hf _)
  have hhit (h k : Fin H) (h' : 2*ε < F h k) : diff h k ∈ hits e L H M f x := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (diff_lt h k),?_⟩
    have h'' : F h k ≤ ‖mean e L (corr f (diff h k • x))‖ + ε := by
      unfold diff F
      rcases le_total k.val h.val with hkh | hhk
      · rw [Nat.sub_eq_zero_of_le hkh,add_zero]
        exact (cross_bound hL hx hf hkh k.isLt.le).trans (add_le_add_right hb _)
      rw [Nat.sub_eq_zero_of_le hhk,zero_add,cross_symm e L f x h k]
      exact (cross_bound hL hx hf hhk h.isLt.le).trans (add_le_add_right hb _)
    change ε ≤ _
    linarith
  have h₁ := (lower hM hH hL hx hf hb hm).trans
    (pair_bound hH (by unfold ε; positivity) F hF hhit)
  change 4 * ε ≤ _ at h₁
  rw [mul_div_assoc] at h₁
  have h₂ : ε ≤ ((hits e L H M f x).card:ℝ)/H := by linarith
  rw [show ε = (16*(M:ℝ)^2)⁻¹ from rfl, inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,mul_comm] at h₂
  exact_mod_cast h₂

end SarnakK.PrimeTransfer.MarkWave.Weyl
