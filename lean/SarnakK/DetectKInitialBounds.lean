module

public import SarnakK.DetectKControlled
public import SarnakK.DetectKInitial

/-! # Uniform logarithmic bounds for the initial one-parameter model

Pass to ordinary coordinates, take two binary products, and pass back.
For conjugation the two products compare with those obtained by replacing
the middle point with the identity. For a commutator, use the same binary
products to keep a single denominator at each step. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators commutatorElement

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M B : ℕ} {A : X.CentralData s M}
    {x y a b : X.G} {δ : ℝ}

def boundsCost (s : ℕ) := pointCost s * (2*s+2) * (2*s+2) * speedCost s

theorem boundsCost_pos (s : ℕ) : 0 < boundsCost s := by
  have hs := inverse_pos s
  unfold boundsCost pointCost speedCost
  positivity

theorem boundsCost_pow (s B : ℕ) :
    B ^ boundsCost s = (((B ^ pointCost s) ^ (2*s+2)) ^ (2*s+2)) ^ speedCost s := by
  rw [boundsCost, pow_mul B _ (speedCost s), pow_mul B _ (2*s+2), pow_mul B _ (2*s+2)]

theorem lieCoord_inv (A : X.CentralData s M) (x : X.G) :
    X.lieCoord s x⁻¹ = -X.lieCoord s x := by
  simpa only [OneParameter.model_log] using (OneParameter.model A).log_inv x

theorem ShortVector.neg {I : Type} [Fintype I] {v : I → ℝ} (hv : ShortVector B v) :
    ShortVector B (-v) := by
  obtain ⟨q,hq,hq',hr⟩ := hv.rational
  refine ⟨by rw [norm_neg]; exact hv.norm_le, q, hq, hq', ?_⟩
  intro i
  obtain ⟨n,hn⟩ := hr i
  exact ⟨-n, by rw [Pi.neg_apply, mul_neg, hn, Int.cast_neg]⟩

theorem Control.coord_mul_bound (h : Control A B)
    (hx : ‖X.coord x‖ ≤ B) (hy : ‖X.coord y‖ ≤ B) :
    ‖X.coord (x*y)‖ ≤ (↑(B^(2*s+2)):ℝ) :=
  (h.controlled_mul (δ := 1) (x := x) (y := y)
    ⟨hx, by rwa [mul_one]⟩ ⟨hy, by rwa [mul_one]⟩).norm_le

theorem Control.coord_mul_diff (h : Control A B)
    (hx : ‖X.coord x‖ ≤ B) (hy : ‖X.coord y‖ ≤ B)
    (ha : ‖X.coord a‖ ≤ B) (hb : ‖X.coord b‖ ≤ B)
    (hd : 0 ≤ δ) (h₁ : ‖X.coord x-X.coord a‖ ≤ (B:ℝ)*δ)
    (h₂ : ‖X.coord y-X.coord b‖ ≤ (B:ℝ)*δ) :
    ‖X.coord (x*y)-X.coord (a*b)‖ ≤ (↑(B^(2*s+2)):ℝ)*δ := by
  have he := A.law.product_lip le_rfl h.one hx hy ha hb h₁ h₂
  rw [← mul_assoc _ (B:ℝ) δ] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ hd)
  rw [Nat.cast_pow]
  calc
    _ ≤ (B:ℝ) * B^s * B := by gcongr; exact h.law
    _ ≤ _ := by rw [← pow_succ',← pow_succ]; exact pow_le_pow_right₀ h.one (by omega)

theorem Control.coord_conj (h : Control A B)
    (hx : ‖X.coord x‖ ≤ B) (hi : ‖X.coord x⁻¹‖ ≤ B)
    (hy : Controlled B δ (X.coord y)) :
    Controlled ((B^(2*s+2))^(2*s+2)) δ (X.coord (x*y*x⁻¹)) := by
  have hd := hy.nonneg h.pos
  have he := h.coord_mul_diff (a := x) (b := 1) hx hy.norm_le hx
    (by rw [A.law.zero,norm_zero]; positivity) hd
    (by rw [sub_self,norm_zero]; positivity) (by rw [A.law.zero,sub_zero]; exact hy.small)
  rw [mul_one] at he
  have hc : B ≤ B^(2*s+2) := Nat.le_self_pow (by omega) _
  have hi' := hi.trans (Nat.cast_le.mpr hc)
  have hx' := hx.trans (Nat.cast_le.mpr hc)
  have hp := h.coord_mul_bound hx hy.norm_le
  have h' := h.mono hc
  refine ⟨h'.coord_mul_bound hp hi', ?_⟩
  have ht := h'.coord_mul_diff hp hi' hx' hi' hd he
    (by rw [sub_self,norm_zero]; positivity)
  rwa [mul_inv_cancel,A.law.zero,sub_zero] at ht

theorem Control.coord_short_mul (h : Control A B)
    (hx : ShortVector B (X.coord x)) (hy : ShortVector B (X.coord y)) :
    ShortVector (B^(2*s+2)) (X.coord (x*y)) := by
  obtain ⟨q,hq,hq',hr⟩ := hx.rational
  obtain ⟨u,hu,hu',ht⟩ := hy.rational
  obtain ⟨D,hD,hL⟩ := h.laws
  have h₁ : Related X.coord 1 q x x := fun i => Cong.same (hr i).choose_spec
  have h₂ : Related X.coord 1 u y y := fun i => Cong.same (ht i).choose_spec
  refine ⟨h.coord_mul_bound hx.norm_le hy.norm_le, productCost D s q u,
    productCost_pos hL.pos hq hu, ?_, fun i => denom_of_cong (hL.product h₁ h₂ i)⟩
  calc
    _ ≤ B * (B*B)^s := Nat.mul_le_mul hD (Nat.pow_le_pow_left (Nat.mul_le_mul hq' hu') _)
    _ = B^(2*s+1) := by rw [← pow_two, ← pow_mul, pow_succ']
    _ ≤ _ := Nat.pow_le_pow_right h.pos (by omega)

theorem Control.point_bound (h : Control A B) (hx : ‖X.lieCoord s x‖ ≤ (B:ℝ)) :
    ‖X.coord x‖ ≤ (↑(B^pointCost s):ℝ) :=
  (h.controlled_inverse (x := x) (δ := 1) ⟨hx, by rwa [mul_one]⟩).norm_le

theorem Control.bounds_mul (h : Control A B) :
    ∀ x y : X.G, ‖X.lieCoord s x‖ ≤ (B:ℝ) → ‖X.lieCoord s y‖ ≤ (B:ℝ) →
      ‖X.lieCoord s (x*y)‖ ≤ (↑(B^boundsCost s):ℝ) := by
  intro x y hx hy
  let N := B^pointCost s
  have hc : B ≤ N := Nat.le_self_pow (pow_pos (inverse_pos s) _).ne' _
  have h₁ : N ≤ N^(2*s+2) := Nat.le_self_pow (by omega) _
  have h₂ : N^(2*s+2) ≤ (N^(2*s+2))^(2*s+2) := Nat.le_self_pow (by omega) _
  have hp := (h.mono hc).coord_mul_bound (h.point_bound hx) (h.point_bound hy)
  have hq := hp.trans (Nat.cast_le.mpr h₂)
  rw [boundsCost_pow]
  exact ((h.mono ((hc.trans h₁).trans h₂)).controlled_log
    (x := x*y) (δ := 1) ⟨hq,by rwa [mul_one]⟩).norm_le

theorem Control.bounds_conj (h : Control A B) :
    ∀ x y : X.G, ‖X.lieCoord s x‖ ≤ (B:ℝ) → ‖X.lieCoord s y‖ ≤ (1:ℝ) →
      ‖X.lieCoord s (x*y*x⁻¹)‖ ≤ (↑(B^boundsCost s):ℝ)*‖X.lieCoord s y‖ := by
  intro x y hx hy
  let N := B^pointCost s
  have hc : B ≤ N := Nat.le_self_pow (pow_pos (inverse_pos s) _).ne' _
  have h₁ : N ≤ N^(2*s+2) := Nat.le_self_pow (by omega) _
  have h₂ : N^(2*s+2) ≤ (N^(2*s+2))^(2*s+2) := Nat.le_self_pow (by omega) _
  have hi : ‖X.lieCoord s x⁻¹‖ ≤ (B:ℝ) := by rw [lieCoord_inv A,norm_neg]; exact hx
  have hv : Controlled B ‖X.lieCoord s y‖ (X.lieCoord s y) :=
    ⟨hy.trans h.one, le_mul_of_one_le_left (norm_nonneg _) h.one⟩
  have hp := (h.mono hc).coord_conj (h.point_bound hx) (h.point_bound hi)
    (h.controlled_inverse hv)
  rw [boundsCost_pow]
  exact ((h.mono ((hc.trans h₁).trans h₂)).controlled_log hp).small

theorem Control.bounds_comm_short (h : Control A B)
    (hx : ShortVector B (X.lieCoord s x)) (hy : ShortVector B (X.lieCoord s y)) :
    ShortVector (B^boundsCost s) (X.lieCoord s ⁅x,y⁆) := by
  let N := B^pointCost s
  have hc : B ≤ N := Nat.le_self_pow (pow_pos (inverse_pos s) _).ne' _
  have h₁ : N ≤ N^(2*s+2) := Nat.le_self_pow (by omega) _
  have h₂ : N^(2*s+2) ≤ (N^(2*s+2))^(2*s+2) := Nat.le_self_pow (by omega) _
  have hxi : ShortVector B (X.lieCoord s x⁻¹) := by rw [lieCoord_inv A]; exact hx.neg
  have hyi : ShortVector B (X.lieCoord s y⁻¹) := by rw [lieCoord_inv A]; exact hy.neg
  have hp := (h.mono hc).coord_short_mul (h.inverse hx) (h.inverse hy)
  have hq := (h.mono hc).coord_short_mul (h.inverse hxi) (h.inverse hyi)
  have ht := (h.mono (hc.trans h₁)).coord_short_mul hp hq
  rw [commutatorElement_def, mul_assoc (x*y), boundsCost_pow]
  exact (h.mono ((hc.trans h₁).trans h₂)).logarithm ht

theorem Control.bounds_comm (h : Control A B) :
    ∀ v w : X.I → ℤ, Short.size B v → Short.size B w →
      ShortVector (B^boundsCost s)
        (X.lieCoord s ⁅A.logarithm.symm (Short.row v), A.logarithm.symm (Short.row w)⁆) := by
  intro v w hv hw
  apply h.bounds_comm_short
  · rw [← A.log_eq, Equiv.apply_symm_apply]
    exact ShortVector.integer h.pos hv
  rw [← A.log_eq, Equiv.apply_symm_apply]
  exact ShortVector.integer h.pos hw

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
