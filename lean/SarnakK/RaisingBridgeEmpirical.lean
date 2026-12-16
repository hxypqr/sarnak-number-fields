module

public import SarnakK.RaisingBridgeChoice
public import Mathlib.Analysis.Complex.Basic

/-!
# Empirical approximation of a complex word

Real and imaginary coordinates are tested in one application of the
weighted concentration lemma. The resulting list of atoms is shared
by all sites, including both coordinates at each site.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Real
open scoped Classical

variable {I V : Type} [Fintype I] [Fintype V]

omit [Fintype V] in
theorem mixture_bound (w : I → ℝ) (hn : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (f : I → V → ℂ) {B : ℝ} (hf : ∀ i v, ‖f i v‖ ≤ B) (v : V) :
    ‖(∑ i, w i • f i) v‖ ≤ B := by
  rw [Finset.sum_apply]
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ i, w i * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn i)]
      exact mul_le_mul_of_nonneg_left (hf i v) (hn i)
    _ = _ := by rw [← Finset.sum_mul,h1,one_mul]

theorem complex_sample [Nonempty V] (w : I → ℝ) (hn : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (f : I → V → ℂ)
    (hf : ∀ i v, ‖f i v‖ ≤ 1) {m : ℕ} {η : ℝ} (hm : 0 < m) (he : 0 < η) (he' : η ≤ 4)
    (hs : 32 * log (4 * Fintype.card V) ≤ (m : ℝ) * η^2) :
    ∃ a : Fin m → I, ∀ v,
      ‖((m : ℝ)⁻¹ • ∑ k, f (a k)) v - (∑ i, w i • f i) v‖ ≤ 2 * η := by
  let z := ∑ i, w i • f i
  let u (i : I) (v : V) := f i v - z v
  let g (j : Bool × V) (i : I) := if j.1 then (u i j.2).re else (u i j.2).im
  have hu (v : V) : ∑ i, w i • u i v = 0 := by
    simp only [u,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h1,one_smul]
    unfold z
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,sub_self]
  have h₀ (j : Bool × V) : ∑ i, w i * g j i = 0 := by
    obtain ⟨b,v⟩ := j
    cases b
    · simpa [g,Complex.im_sum,Complex.smul_im] using congrArg Complex.im (hu v)
    · simpa [g,Complex.re_sum,Complex.smul_re] using congrArg Complex.re (hu v)
  have h₂ (j : Bool × V) (i : I) : |g j i| ≤ 2 := by
    have h' : ‖u i j.2‖ ≤ 2 := (norm_sub_le _ _).trans
      ((add_le_add (hf i _) (mixture_bound w hn h1 f hf _)).trans (by norm_num))
    unfold g
    split
    · exact (Complex.abs_re_le_norm _).trans h'
    · exact (Complex.abs_im_le_norm _).trans h'
  have hs' : 32 * log (2 * Fintype.card (Bool × V)) ≤ (m : ℝ) * η^2 := by
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc]
    norm_num
    exact hs
  obtain ⟨a,ha⟩ := simultaneous_sample w hn h1 g h₀ h₂ he he' hs'
  refine ⟨a,fun v => ?_⟩
  have hre : |(∑ k, u (a k) v).re| ≤ (m : ℝ) * η := by
    simpa [g,Complex.re_sum] using ha (true,v)
  have him : |(∑ k, u (a k) v).im| ≤ (m : ℝ) * η := by
    simpa [g,Complex.im_sum] using ha (false,v)
  have hh := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hre him)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hadd : ((m : ℝ)⁻¹ • ∑ k, f (a k)) v - z v =
      (m : ℝ)⁻¹ • ∑ k, u (a k) v := by
    simp only [u,Pi.smul_apply,Finset.sum_apply,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ,← mul_smul,inv_mul_cancel₀ hm'.ne',one_smul]
  rw [hadd,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm'),inv_mul_le_iff₀ hm']
  exact hh.trans (le_of_eq (by ring))

end SarnakK.PrimeTransfer
