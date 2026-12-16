module

public import SarnakK.DetectKShift
public import SarnakK.DetectKCauchy

/-! # Short shift averages preserve a large cube correlation -/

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

variable {C H L : ℕ} {x : 𝓞 K} {f : 𝓞 K → ℂ}

theorem shifted_error (hH : 0 < H) (hL : 0 < L) (hx : Translation e x C)
    (hf : ∀ t, ‖f t‖ ≤ 1) :
    ‖(𝔼 h : Fin H, mean e L fun t => f (t+h.val • x))-mean e L f‖ ≤ (H:ℝ)*C/L := by
  let _ : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  rw [← Fintype.expect_const (ι := Fin H) (mean e L f), ← Finset.expect_sub_distrib]
  apply Periodic.avg_norm
  intro h
  refine ((hx.nsmul h.val) L hL f hf).trans ?_
  rw [Nat.cast_mul]
  gcongr
  exact h.isLt.le

def corr (f : 𝓞 K → ℂ) (x t : 𝓞 K) := f (t+x) * conj (f t)

def cross (f : 𝓞 K → ℂ) (x : 𝓞 K) (h k : ℕ) (t : 𝓞 K) :=
  f (t+h • x) * conj (f (t+k • x))

omit [NumberField K] in
theorem corr_norm (hf : ∀ t, ‖f t‖ ≤ 1) (y t : 𝓞 K) : ‖corr f y t‖ ≤ 1 := by
  rw [corr,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hf _)).trans (hf _)

theorem cross_symm (e : Coordinates K) (L : ℕ) (f : 𝓞 K → ℂ) (x : 𝓞 K) (h k : ℕ) :
    ‖mean e L (cross f x h k)‖ = ‖mean e L (cross f x k h)‖ := by
  have he : mean e L (cross f x h k) = conj (mean e L (cross f x k h)) := by
    rw [mean,mean,star_expect]
    apply Finset.expect_congr rfl
    intro z _
    rw [cross,cross,map_mul,starRingEnd_self_apply,mul_comm]
  rw [he,RCLike.norm_conj]

theorem cross_bound (hL : 0 < L) (hx : Translation e x C) (hf : ∀ t, ‖f t‖ ≤ 1)
    {h k : ℕ} (hkh : k ≤ h) (hk : k ≤ H) :
    ‖mean e L (cross f x h k)‖ ≤
      ‖mean e L (corr f ((h-k) • x))‖ + (H:ℝ)*C/L := by
  have he : cross f x h k = fun t => corr f ((h-k) • x) (t+k • x) := by
    funext t
    rw [cross,corr,add_assoc,← add_smul,Nat.add_sub_of_le hkh]
  rw [he,add_comm]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add_left ?_ _)
  refine ((hx.nsmul k) L hL _ (corr_norm hf _)).trans ?_
  rw [Nat.cast_mul]
  gcongr

end SarnakK.PrimeTransfer.MarkWave.Weyl
