module

public import SarnakK.DetectKInitialPath
public import SarnakK.DetectKInteger
public import SarnakK.DetectKMany

/-! # Scalar van der Corput estimates on the zero-based interval -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev OrdinaryLaw
open scoped Classical BigOperators ComplexConjugate

def mean (L : ℕ) (g : ℕ → ℂ) := 𝔼 n : Fin L, g n.val

def Large (L M : ℕ) (g : ℕ → ℂ) := (M:ℝ)⁻¹ ≤ ‖mean L g‖

def correlate (g : ℕ → ℂ) (k n : ℕ) := g (n+k) * conj (g n)

namespace Integer

local notation "e₁" => integralCoordinates ℚ
local notation "ι" => Fin (Module.finrank ℚ ℚ)
local notation "𝕆" => 𝓞 ℚ

def extendSeries (g : ℕ → ℂ) (t : 𝕆) : ℂ := g ((e₁ t axis)-1).toNat

theorem axis_eq (i : ι) : i = axis := by
  apply Fin.ext
  have hi : i.val < 1 := i.isLt.trans_eq (Module.finrank_self ℚ)
  change i.val = 0
  omega

def seriesEquiv (L : ℕ) : (ι → Fin L) ≃ Fin L where
  toFun z := z axis
  invFun n := fun _ => n
  left_inv z := funext fun i => congrArg z (axis_eq i).symm
  right_inv _ := rfl

theorem translate_unit : Weyl.Translation e₁ unit 2 := by
  have he : unit = timeBasis e₁ axis := by
    unfold unit timeBasis
    congr 1
    funext i
    rw [axis_eq i, Pi.single_eq_same]
  rw [he]
  exact Weyl.Translation.basis _ _

theorem extend_apply {L : ℕ} (g : ℕ → ℂ) (z : ι → Fin L) :
    extendSeries g ((e₁).symm (Central.gridPoint z)) = g (z axis).val := by
  rw [extendSeries,AddEquiv.apply_symm_apply,Central.gridPoint]
  congr 1
  omega

theorem extend_shift {L : ℕ} (g : ℕ → ℂ) (k : ℕ) (z : ι → Fin L) :
    extendSeries g ((e₁).symm (Central.gridPoint z) + k • unit) = g ((z axis).val+k) := by
  rw [extendSeries, map_add, Pi.add_apply, map_nsmul, unit, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply, Pi.smul_apply, nsmul_eq_mul, mul_one, Central.gridPoint]
  congr 1
  omega

theorem series_mean (L : ℕ) (g : ℕ → ℂ) : Weyl.mean e₁ L (extendSeries g) = mean L g := by
  apply Fintype.expect_equiv (seriesEquiv L)
  exact extend_apply g

theorem series_corr (L : ℕ) (g : ℕ → ℂ) (k : ℕ) :
    Weyl.mean e₁ L (Weyl.corr (extendSeries g) (k • unit)) = mean L (correlate g k) := by
  apply Fintype.expect_equiv (seriesEquiv L)
  intro z
  rw [Weyl.corr,extend_apply,extend_shift]
  rfl

end Integer

open Integer

theorem many {L M : ℕ} {g : ℕ → ℂ} (hm : 0 < M) (hl : 48*M^2 ≤ L)
    (hg : ∀ n, ‖g n‖ ≤ 1) (hh : Large L M g) :
    ∃ A ⊆ Finset.range L, L ≤ 1536*M^4*A.card ∧ ∀ i ∈ A, Large L (16*M^2) (correlate g i) := by
  let b := 48*M^2
  let H := L/b
  have hb : 0 < b := by unfold b; positivity
  have hl' := hb.trans_le hl
  have hH : 0 < H := Nat.div_pos hl hb
  have h₁ : H*b ≤ L := Nat.div_mul_le_self _ _
  have h₂ : L ≤ 2*H*b := by
    have h' : L < (H+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self H)
    exact h'.le.trans (Nat.mul_le_mul_right b (by omega))
  have he : (H:ℝ)*↑(2:ℕ)/L ≤ (16*(M:ℝ)^2)⁻¹ := by
    have h' : H*2*(16*M^2) ≤ L := by
      refine le_trans ?_ h₁
      calc
        _ = H*(32*M^2) := by ring
        _ ≤ H*b := Nat.mul_le_mul_left H (Nat.mul_le_mul_right _ (by decide : 32 ≤ 48))
    rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast h'
  let A := Weyl.hits (integralCoordinates ℚ) L H M (extendSeries g) Integer.unit
  have hc : H ≤ 16*M^2*A.card := Weyl.count_hits hm hH hl' translate_unit
    (f := extendSeries g) (fun t => hg _) he
    (by rw [series_mean]; exact hh)
  refine ⟨A,(Finset.filter_subset _ _).trans (Finset.range_mono (Nat.div_le_self _ _)),?_,?_⟩
  · calc
      L ≤ 2*H*b := h₂
      _ ≤ 2*(16*M^2*A.card)*b := by gcongr
      _ = 1536*M^4*A.card := by unfold b; ring
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).2
  rw [series_corr] at hi'
  rw [Large,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact hi'

end SarnakK.PrimeTransfer.MarkWave.OneParameter
