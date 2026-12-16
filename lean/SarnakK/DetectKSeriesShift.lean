module

public import SarnakK.DetectKSeries

/-! # Transferring a large interval mean to short arithmetic progressions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField
open scoped Classical BigOperators

variable {L M N D : ℕ} {g f : ℕ → ℂ}

theorem shifted_mean (hl : 0 < L) (hg : ∀ n, ‖g n‖ ≤ 1) (i : ℕ) :
    ‖mean L (fun t => g (t+i)) - mean L g‖ ≤ (i:ℝ)*2/L := by
  have h := (Integer.translate_unit.nsmul i) L hl (Integer.extendSeries g) (fun t => hg _)
  have he : Weyl.mean (integralCoordinates ℚ) L (fun t =>
      Integer.extendSeries g (t+i • Integer.unit)) = mean L (fun t => g (t+i)) := by
    apply Fintype.expect_equiv (Integer.seriesEquiv L)
    exact Integer.extend_shift g i
  rwa [he,Integer.series_mean,Nat.cast_mul,Nat.cast_ofNat] at h

theorem shifted_large (hm : 0 < M) (hl : 0 < L) (hn : 0 < N) (hd : 8*M*D*N ≤ L)
    (hg : ∀ n, ‖g n‖ ≤ 1) (hh : Large L M g) :
    ∃ t < L, Large N (2*M) (fun n => g (t+D*n)) := by
  let _ : Nonempty (Fin L) := ⟨⟨0,hl⟩⟩
  let _ : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let z := 𝔼 t : Fin L, mean N (fun n => g (t.val+D*n))
  have hz : ‖z - mean L g‖ ≤ (4*(M:ℝ))⁻¹ := by
    have he : z = 𝔼 n : Fin N, mean L (fun t => g (t+D*n.val)) := by
      unfold z mean
      rw [Finset.expect_comm]
    rw [he, ← Fintype.expect_const (ι := Fin N) (mean L g), ← Finset.expect_sub_distrib]
    apply Periodic.avg_norm
    intro n
    refine (shifted_mean hl hg (D*n.val)).trans ?_
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have ht : D*n.val*2*(4*M) ≤ L := by
      rw [show D*n.val*2*(4*M) = 8*M*D*n.val by ring]
      exact (Nat.mul_le_mul_left _ n.isLt.le).trans hd
    exact_mod_cast ht
  by_contra! h
  have hw : ‖z‖ ≤ (2*(M:ℝ))⁻¹ := by
    refine Periodic.avg_norm _ (fun t => ?_)
    have ht := lt_of_not_ge (show ¬ ((↑(2*M):ℝ)⁻¹ ≤
      ‖mean N (fun n => g (t.val+D*n))‖) from h t.val t.isLt)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ht.le
  have hu := norm_le_norm_sub_add (mean L g) z
  rw [norm_sub_rev] at hu
  have hf : (4*(M:ℝ))⁻¹+(2*(M:ℝ))⁻¹ < (M:ℝ)⁻¹ := by
    field_simp
    norm_num
  exact hf.not_ge ((show (M:ℝ)⁻¹ ≤ ‖mean L g‖ from hh).trans (hu.trans (add_le_add hz hw)))

theorem close_large (hm : 0 < M) (hl : 0 < L) (hh : Large L (2*M) g)
    (hc : ∀ n < L, ‖g n - f n‖ ≤ ((4:ℝ)*M)⁻¹) : Large L (4*M) f := by
  let _ : Nonempty (Fin L) := ⟨⟨0,hl⟩⟩
  have he : ‖mean L g - mean L f‖ ≤ (4*(M:ℝ))⁻¹ := by
    unfold mean
    rw [← Finset.expect_sub_distrib]
    exact Periodic.avg_norm _ (fun i => hc i.val i.isLt)
  rw [Large,Nat.cast_mul,Nat.cast_ofNat] at hh ⊢
  have hf : (4*(M:ℝ))⁻¹ + (4*(M:ℝ))⁻¹ = (2*(M:ℝ))⁻¹ := by field_simp; ring
  linarith only [he,hf,hh,norm_le_norm_sub_add (mean L g) (mean L f)]

end SarnakK.PrimeTransfer.MarkWave.OneParameter
