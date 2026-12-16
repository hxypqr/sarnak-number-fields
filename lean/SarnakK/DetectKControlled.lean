module

public import SarnakK.DetectKVelocity

/-! # Two-scale real bounds in ordinary and logarithmic coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


variable {x : X.G}

variable {δ : ℝ} {I : Type} [Fintype I]

structure Controlled (B : ℕ) (δ : ℝ) (v : I → ℝ) : Prop where
  norm_le : ‖v‖ ≤ B
  small : ‖v‖ ≤ (B:ℝ)*δ

namespace Controlled

variable {v w : I → ℝ}

theorem nonneg (hv : Controlled B δ v) (hb : 0 < B) : 0 ≤ δ := by
  have hp : (0:ℝ) < B := by exact_mod_cast hb
  exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv.small) hp

theorem mono (hv : Controlled B δ v) (hb : B ≤ P) (hδ : 0 ≤ δ) : Controlled P δ v :=
  ⟨hv.norm_le.trans (Nat.cast_le.mpr hb),
   hv.small.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hδ)⟩

theorem zero (B : ℕ) (hδ : 0 ≤ δ) : Controlled B δ (0 : I → ℝ) :=
  ⟨by simp, by rw [norm_zero]; positivity⟩

theorem sub (hv : Controlled B δ v) (hw : Controlled B δ w) (hb : 2 ≤ B) :
    Controlled (B^2) δ (v-w) := by
  have hδ := hv.nonneg (by omega)
  have hl : (B:ℝ) + B ≤ (↑(B^2) : ℝ) := by
    rw [Nat.cast_pow, pow_two, ← two_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
  refine ⟨(norm_sub_le _ _).trans ((add_le_add hv.norm_le hw.norm_le).trans hl),
    (norm_sub_le _ _).trans ((add_le_add hv.small hw.small).trans ?_)⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hl hδ

end Controlled

theorem Control.controlled_mul (h : Control A B) {y : X.G}
    (hx : Controlled B δ (X.coord x)) (hy : Controlled B δ (X.coord y)) :
    Controlled (B^(2*s+2)) δ (X.coord (x*y)) := by
  have hd := hx.nonneg h.pos
  have hl : (lawCost (Fintype.card X.I) s M:ℝ) * B^s * B ≤ (↑(B^(2*s+2)):ℝ) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ (B:ℝ) * B^s * B := by gcongr; exact h.law
      _ ≤ _ := by rw [← pow_succ',← pow_succ]; exact pow_le_pow_right₀ h.one (by omega)
  refine ⟨(A.law.product le_rfl h.one hx.norm_le hy.norm_le).trans
    ((le_mul_of_one_le_right (by positivity) h.one).trans hl),?_⟩
  have hz : ‖X.coord 1‖ ≤ (B:ℝ) := by rw [A.law.zero,norm_zero]; positivity
  have hx' : ‖X.coord x-X.coord 1‖ ≤ (B:ℝ)*δ := by rw [A.law.zero,sub_zero]; exact hx.small
  have hy' : ‖X.coord y-X.coord 1‖ ≤ (B:ℝ)*δ := by rw [A.law.zero,sub_zero]; exact hy.small
  have hu := A.law.product_lip le_rfl h.one hx.norm_le hy.norm_le hz hz hx' hy'
  rw [one_mul,A.law.zero,sub_zero,← mul_assoc _ (B:ℝ) δ] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right hl hd)

theorem Control.controlled_powers (h : Control A B) (hx : Controlled B δ (X.coord x))
    (n : ℕ) : ∀ m ≤ n, Controlled (B^powerCost s n) δ (X.coord (x^m)) := by
  have hd := hx.nonneg h.pos
  induction n with
  | zero =>
    intro m hm
    rw [show m = 0 by omega,pow_zero,A.law.zero]
    exact Controlled.zero _ hd
  | succ n ih =>
    intro m hm
    let N := B^powerCost s n
    have hb : B ≤ N := Nat.le_self_pow (power_pos _ _).ne' _
    rw [show B^powerCost s (n+1) = N^(2*s+2) by unfold N powerCost; rw [pow_succ (2*s+2),pow_mul]]
    rcases Nat.lt_or_eq_of_le hm with he|rfl
    · exact (ih m (by omega)).mono (Nat.le_self_pow (by omega) N) hd
    rw [pow_succ x]
    exact (h.mono hb).controlled_mul (ih n le_rfl) (hx.mono hb hd)

theorem Control.controlled_log (h : Control A B) (hx : Controlled B δ (X.coord x)) :
    Controlled (B^speedCost s) δ (X.lieCoord s x) := by
  have hs := (A.positive A.j).trans_le (A.bound _)
  have hd := hx.nonneg h.pos
  have hh := h.controlled_powers hx (s+1)
  let N := B^powerCost s (s+1)
  have aux (t : ℝ) (ht : 0 ≤ t) (hn : ∀ n ≤ s+1, ‖X.coord (x^n)‖ ≤ (N:ℝ)*t) :
      ‖X.lieCoord s x‖ ≤ (↑(B^speedCost s):ℝ)*t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [A.log_flow,Real.norm_eq_abs,← blend_coeff ((A.power_degree x i).trans (A.bound i))
      (A.nat_powers x i).choose_spec.2]
    have hp (n : ℕ) (_ : 1 ≤ n) (h' : n ≤ s+1) : |X.coord (x^n) i| ≤ (N:ℝ)*t := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans (hn n h')
    refine (blend_bound (by positivity) hs hp).trans ?_
    rw [speedCost,pow_succ,Nat.cast_mul, mul_right_comm (N:ℝ) t]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.blend) (Nat.cast_nonneg _)) ht
  exact ⟨by simpa only [mul_one] using aux 1 zero_le_one (fun n hn => by
    rw [mul_one]; exact (hh n hn).norm_le), aux δ hd (fun n hn => (hh n hn).small)⟩

theorem Control.controlled_inverse (h : Control A B) (hx : Controlled B δ (X.lieCoord s x)) :
    Controlled (B^pointCost s) δ (X.coord x) := by
  have h₀ := h.pos
  have hδ := hx.nonneg h₀
  have hS : 0 < speedCost s := Nat.succ_pos _
  have hi := inverse_pos s
  have aux (n : ℕ) : ∃ w, Controlled (B^(inverseStep s ^ n)) δ w ∧
      ∀ i, X.degree i ≤ n → w i = X.coord x i := by
    induction n with
    | zero =>
      exact ⟨0,Controlled.zero _ hδ,fun i hi => ((A.positive i).not_ge hi).elim⟩
    | succ n ih =>
      obtain ⟨w,hw,he⟩ := ih
      let N := B^(inverseStep s ^ n)
      have hb : B ≤ N := Nat.le_self_pow (by positivity) B
      have hn := h₀.trans_le hb
      let u := X.coord.symm w
      have hu : X.coord u = w := X.coord.apply_symm_apply _
      have hv := (h.mono hb).controlled_log (x := u) (by rw [hu]; exact hw)
      have hN : N ≤ N^speedCost s := Nat.le_self_pow hS.ne' N
      have h₂ : 2 ≤ N^speedCost s := (h.two.trans hb).trans hN
      have ha := hv.sub (hw.mono hN hδ) h₂
      have h₃ := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (N^speedCost s)
      have ha' := (hx.mono ((hb.trans hN).trans h₃) hδ).sub ha (h₂.trans h₃)
      refine ⟨X.lieCoord s x-(X.lieCoord s u-w),?_,?_⟩
      · rw [pow_succ (inverseStep s),pow_mul B,show inverseStep s = speedCost s*2*2 from rfl,
          pow_mul _ _ 2,pow_mul _ _ 2]
        exact ha'
      intro i hdeg
      have hd := A.log_delta (x := x) (y := u) i (fun j hj => by rw [hu,he j (by omega)])
      rw [hu] at hd
      simp only [Pi.sub_apply]
      linarith only [hd]
  obtain ⟨w,hw,he⟩ := aux s
  rwa [show w = X.coord x from funext fun i => he i (A.bound i)] at hw

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal

