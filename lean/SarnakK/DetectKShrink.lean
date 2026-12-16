module

public import SarnakK.DetectKCorrection
public import SarnakK.DetectKSlow
public import SarnakK.DetectKSeriesShift

/-! # Keeping a large mean on a progression while the smooth correction is frozen -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators commutatorElement

variable {I : Type} [Fintype I] {r B H L M P T d c s q : ℕ}

variable {G : Type} [Group G] {C : Model G I} {S : Scheme C}
    {x y z : G} {a : I → ℤ} {w : I ⊕ I → ℤ} {f : ℕ → G}
    {D : Chart (S.V 1) (S.V 2) B H}

namespace Scheme
open Polynomial Layers
variable {ψ : G → ℂ} {D t b N n : ℕ}

def chopRate (d c : ℕ) := slowCost d + 5 + (4+c) + 2

def price (d c r : ℕ) := (chopRate d c+1)*(c+1)+(r+5)+4

theorem price_tower (d c : ℕ) {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => price d c (u n)) :=
  ((TowerBound.const _).add (hu.add (TowerBound.const 5))).add (TowerBound.const 4)

theorem chop_le_price (d c r : ℕ) : chopRate d c+1 ≤ price d c r := by
  unfold price
  exact (Nat.le_mul_of_pos_right _ (show 0 < c+1 by omega)).trans (by omega)

theorem chop_size (hb : 11 ≤ B) (hd : D ≤ B^(4+c)) (d : ℕ) :
    8*B*D ≤ B^chopRate d c ∧ 4*B^4*slowCost d*D ≤ B^chopRate d c ∧
      (d+1)*B*B ≤ B^chopRate d c := by
  have hp : 0 < B := by omega
  have hs : slowCost d ≤ B^slowCost d := exp_dom (by omega) _
  have hs' : d+1 ≤ slowCost d := Nat.le_mul_of_pos_left _ (by positivity)
  constructor
  · refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega : 8 ≤ B)) hd).trans ?_
    rw [← pow_two,← pow_add]
    exact Nat.pow_le_pow_right hp (by unfold chopRate; omega)
  constructor
  · refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega : 4 ≤ B))
      hs) hd).trans ?_
    rw [← pow_succ',← pow_add,← pow_add]
    exact Nat.pow_le_pow_right hp (by unfold chopRate; omega)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hs'.trans hs))).trans ?_
  rw [← pow_succ,← pow_succ]
  exact Nat.pow_le_pow_right hp (by unfold chopRate; omega)

theorem chop_length (hb : 2 ≤ B) {j : ℕ} (hl : B^j ≤ L) :
    ∃ N : ℕ, 0 < N ∧ B^j*N ≤ L ∧ L ≤ B^(j+1)*N := by
  have hp : 0 < B^j := by positivity
  have hn := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hl : 1*B^j ≤ L)
  refine ⟨L/B^j,hn,Nat.mul_div_le _ _,?_⟩
  have ha : L < B^j * (L/B^j+1) := (Nat.div_lt_iff_lt_mul hp).mp
    (Nat.lt_succ_self _) |>.trans_eq (mul_comm _ _)
  rw [pow_succ,mul_assoc]
  exact ha.le.trans (Nat.mul_le_mul_left _ (by nlinarith))

namespace Correction
variable (A : S.Correction d L B f a)

theorem shifted_period (hp : S.Period ψ b (Short.row A.v)) (t n : ℕ) :
    ∃ y ∈ S.periods ψ, A.right t*y = A.right (t+A.q*A.m*b*n) := by
  obtain ⟨w,hw⟩ := A.split.step b t n
  refine ⟨_,hp.integer w,?_⟩
  rw [right,wavePath,wavePath,C.exp_add,← hw,add_sub_cancel]

theorem log_left (hL : 0 < L) (ht : t < L) :
    ‖C.log (A.left t)‖ ≤ (↑((d+1)*B*B):ℝ) := by
  rw [left,wavePath,Equiv.apply_symm_apply,norm_smul,Real.norm_eq_abs,Nat.cast_mul]
  exact mul_le_mul (slow_value hL (A.split.smooth.trans A.low) A.split.small ht)
    (row_norm A.short) (norm_nonneg _) (by positivity)

theorem log_slow (hL : 0 < L) (ht : t < L) (hn : D*n ≤ L) :
    ‖C.log (A.left (t+D*n)*(A.left t)⁻¹)‖ ≤ ((slowCost d*B*D*n:ℕ)/(L:ℝ))*B := by
  simp only [left,wavePath,← C.exp_neg,← neg_smul,C.exp_add,← sub_eq_add_neg,
    Equiv.apply_symm_apply,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (slow_eval hL (A.split.smooth.trans A.low) A.split.small ht hn)
    (row_norm A.short) (norm_nonneg _) (by positivity)

theorem close (hf : f ∈ S.F.poly.H 0) (h : S.Observable d c B ψ)
    (hp : S.Period ψ b (Short.row A.v)) (hD : D = A.q*A.m*b)
    (hb : 0 < B) (hL : 0 < L) (ht : t < L) (hn : D*n ≤ L)
    (hs : 4*B^4*slowCost d*D*n ≤ L) :
    ‖ψ (f (t+D*n)) - translate (A.left t) ψ (A.restrict D t n)‖ ≤ ((4:ℝ)*B)⁻¹ := by
  let i := t+D*n
  let g := A.restrict D t n
  have hg : g ∈ S.F.H 1 :=
    (S.F.H _).mul_mem (S.start (value (A.poly hf) i)) (A.right_mem _)
  obtain ⟨y,hy,hy'⟩ := A.shifted_period hp t n
  rw [← hD] at hy'
  have he : ψ (f i) = ψ (A.left i*g) := by
    rw [← hy.2.1 _ ((S.F.H _).mul_mem (A.left_mem i) hg)]
    congr 1
    change _ = A.left i*(A.corrected i*A.right t)*y
    rw [mul_assoc,mul_assoc,hy']
    unfold corrected i
    group
  change ‖ψ (f i) - ψ (A.left t*g)‖ ≤ _
  rw [he]
  refine (h.lip _ ((S.F.H _).mul_mem (A.left_mem i) hg) _
    ((S.F.H _).mul_mem (A.left_mem t) hg)).trans ?_
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  refine (mul_le_mul_of_nonneg_left (A.log_slow hL ht hn) (Nat.cast_nonneg _)).trans ?_
  have hh : (4:ℝ)*B^4*slowCost d*D*n ≤ L := by exact_mod_cast hs
  push_cast
  field_simp
  linarith only [hh]

structure Shrunk (A : S.Correction d L B f a) (ψ : G → ℂ) (c P : ℕ) where
  D : ℕ
  pos : 0 < D
  bound : D ≤ P
  N : ℕ
  npos : 0 < N
  length : L ≤ P*N
  t : ℕ
  origin : t < L
  observable : A.axis.compatible.cut.Observable d c P (translate (A.left t) ψ)
  large : Large N P (translate (A.left t) ψ ∘ A.restrict D t)

set_option maxHeartbeats 500000 in
theorem shrink (hw : S.Weight s c B) (h : S.Observable d c B ψ) (hf : f ∈ S.F.poly.H 0)
    (hh : Large L B (ψ ∘ f)) (hb : 11 ≤ B) (hr : Fintype.card I ≤ B) (r : ℕ)
    (hl : B^price d c r ≤ L) :
    Nonempty (A.Shrunk ψ c (B^price d c r)) := by
  let P := B^price d c r
  let T := B^chopRate d c
  have hp : 0 < B := by omega
  have hP : 0 < P := pow_pos hp _
  have hL : 0 < L := hP.trans_le hl
  have hT : B ≤ T := Nat.le_self_pow (by unfold chopRate; omega) _
  have h₁ : B^(chopRate d c+1) ≤ P := Nat.pow_le_pow_right hp (chop_le_price d c r)
  have h₂ : T ≤ P := (Nat.pow_le_pow_right hp (Nat.le_succ _)).trans h₁
  obtain ⟨b,hb₁,hb₂,hb₃⟩ := h.periodic le_rfl A.v A.short A.vec
  let D := A.q*A.m*b
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos A.qpos A.pos) hb₁
  have hD' : D ≤ B^(4+c) := by
    rw [pow_add,pow_succ' B 3]
    exact Nat.mul_le_mul (Nat.mul_le_mul A.qle (A.m_le hr)) hb₂
  obtain ⟨hd,hs,hv⟩ := chop_size hb hD' d
  obtain ⟨N,hn,hn₁,hn₂⟩ := chop_length hw.bounds.two (h₂.trans hl)
  have hstep := (Nat.mul_le_mul_right N hd).trans hn₁
  obtain ⟨t,ht,ht'⟩ := shifted_large hp hL hn hstep (fun i => h.unit _ (S.start (value hf i))) hh
  have hDP : D ≤ P := (Nat.le_mul_of_pos_left D (by positivity : 0 < 8*B)).trans (hd.trans h₂)
  refine ⟨⟨D,hD,hDP,N,hn,hn₂.trans (Nat.mul_le_mul_right _ h₁),t,ht,?_,?_⟩⟩
  · have h' := (h.mono hT le_rfl (by omega)).shift (hw.bounds.mono hT le_rfl)
      (A.left_mem t) ((A.log_left hL ht).trans (Nat.cast_le.mpr hv))
    have htP : T^(c+1) ≤ P := by
      unfold T P
      rw [← pow_mul]
      apply Nat.pow_le_pow_right hp
      exact (Nat.mul_le_mul_right _ (show chopRate d c ≤ chopRate d c+1 by omega)).trans (by unfold price; omega)
    exact A.cut_observable (h'.mono htP le_rfl hP)
  have hB' : 4*B ≤ P := by
    apply le_trans _ h₁
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (by omega : 4 ≤ T)
  refine Large.raise (close_large hp hn ht' ?_) (by positivity) hB'
  intro n hlt
  apply A.close hf h hb₃ rfl hp hL ht
  · exact (Nat.mul_le_mul ((Nat.le_mul_of_pos_left D (by positivity : 0 < 8*B)).trans hd)
      hlt.le).trans hn₁
  exact (Nat.mul_le_mul hs hlt.le).trans hn₁

end Correction
end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter
