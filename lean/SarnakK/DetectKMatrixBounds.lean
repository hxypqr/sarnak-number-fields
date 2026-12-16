module

public import SarnakK.DetectKLiftWeight

/-! # Quantitative rationality of the alternating matrix -/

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

open PolynomialSpace.Horizontal
open Layers Layers.Box

theorem common {J : Type} [Fintype J] {Q : J → ℕ → Prop}
    (hr : Fintype.card J ≤ r) (hb : 0 < B) (h : ∀ i, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ Q i q)
    (hd : ∀ i q m, Q i q → q ∣ m → Q i m) :
    ∃ b : ℕ, 0 < b ∧ b ≤ B^r ∧ ∀ i, Q i b := by
  choose q hq hq' hq'' using h
  refine ⟨∏ i, q i,Finset.prod_pos (fun i _ => hq i),?_,fun i => hd i _ _ (hq'' i)
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩
  calc
    _ ≤ ∏ _ : J, B := Finset.prod_le_prod fun i _ => hq' i
    _ ≤ _ := by rw [Finset.prod_const,Finset.card_univ]; exact Nat.pow_le_pow_right hb hr

namespace Scheme
open OrdinaryLaw Interpolation

theorem bounded_bracket (h : C.Bounds c B) (hs : Short.size P w) (x : G) :
    LocallyBounded C (bracket (C.double.char w) x) := by
  intro v
  obtain ⟨N,hN⟩ := exists_nat_gt (max (B:ℝ) (max ‖C.log x‖ ‖v‖))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hN
  obtain ⟨hx,hv⟩ := max_lt_iff.mp h₂
  refine ⟨(Fintype.card I:ℝ)*(P*((N^c)^c:ℕ)),?_⟩
  intro t ht
  rw [bracket,C.char_vert,Model.char]
  apply scalar_bound le_rfl (vertical_size hs) (by positivity)
  refine h.comm_bound (Nat.cast_le.mp h₁.le) hx.le ?_
  rw [Equiv.apply_symm_apply,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hv.le

theorem integral_entry (h : C.Bounds c B) (hp : B ≤ P)
    {v u : I → ℤ} (hv : Short.size P v) (hu : Short.size P u)
    (hs : Short.size P w) (hr : Fintype.card I ≤ r) (hr' : r ≤ P) :
    |commEntry C w u v| ≤ ((P^(c+2):ℕ):ℝ) ∧
    ∃ t : ℕ, 0 < t ∧ t ≤ P^c ∧ Denom t (commEntry C w u v) := by
  let y := C.log ⁅C.log.symm (Short.row u),C.log.symm (Short.row v)⁆
  have hy : ShortVector (P^c) y := h.rational hp _ _ hu hv
  rw [commEntry,bracket,C.char_vert,Model.char]
  refine ⟨(scalar_bound (hr.trans hr') (vertical_size hs) (by positivity) hy.norm_le).trans ?_,?_⟩
  · push_cast
    exact le_of_eq (by ring)
  obtain ⟨t,ht,ht',ht''⟩ := hy.rational
  choose z hz using ht''
  refine ⟨t,ht,ht',pairing (w ∘ Sum.inl) z,?_⟩
  change (t:ℝ)*(∑ i, (w (.inl i):ℝ)*y i) = _
  rw [pairing,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm,hz,Int.cast_mul]
  rfl

def matrixCost (c r : ℕ) := c*(r*r)+2+(c+2)+4

theorem matrix_tower {u : ℕ → ℕ} (hu : TowerBound u) (c : ℕ) :
    TowerBound (fun n => matrixCost c (u n)) :=
  ((((TowerBound.const c).mul (hu.mul hu)).add (TowerBound.const 2)).add
    (TowerBound.const (c+2))).add (TowerBound.const 4)

theorem matrix_bounds (D : Chart (S.V 1) (S.V 2) B H) (h : C.Bounds c B)
    (hr : Fintype.card I ≤ r) (hr' : r ≤ P) (hp : B ≤ P) (hh : H ≤ P)
    (hs : Short.size P w) (hq : 0 < q) (hq' : q ≤ P) (hx : ‖C.log x‖ ≤ (P:ℝ)) :
    ∃ b : ℕ, 0 < b ∧ b*P ≤ P^matrixCost c r ∧ ∃ κ : D.S → D.S → ℤ,
      Matrix D w q b κ ∧ (∀ v, Short.size (P^matrixCost c r) (κ v)) ∧
      ∀ v, |form (κ v) (abscissa D q x)| ≤ ((P^matrixCost c r:ℕ):ℝ) := by
  have ht : 0 < P := by have := h.two; omega
  have h₁ (u : D.S) : Short.size P u.val := fun i => (D.small _ u.property i).trans hp
  have he (v u : D.S) := integral_entry h hp (h₁ v) (h₁ u) hs hr hr'
  have hc : Fintype.card (D.S × D.S) ≤ r*r := by
    rw [Fintype.card_prod]; exact Nat.mul_le_mul (D.card hr) (D.card hr)
  obtain ⟨b,hb,hb',hb''⟩ := common
    (Q := fun a : D.S × D.S => fun n => Denom n (commEntry C w a.2.val a.1.val))
    hc (pow_pos ht c) (fun a => (he a.1 a.2).2) (fun _ _ _ h hd => h.enlarge hd)
  rw [← pow_mul] at hb'
  have hbe (v u : D.S) := hb'' (v,u)
  choose z hz using hbe
  let κ := fun v u => (q:ℤ)^2*z v u
  let e := c*(r*r)+2+(c+2)
  have hk : Matrix D w q b κ := by
    refine ⟨bounded_bracket h hs,?_⟩
    intro v u
    unfold κ
    rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,← hz]
    ring
  have hsize (v : D.S) : Short.size (P^e) (κ v) := by
    intro u
    have he' : |(κ v u:ℝ)| ≤ ((P^e:ℕ):ℝ) := by
      rw [hk.entry,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ b*(q:ℝ)^2)]
      apply (mul_le_mul (mul_le_mul (Nat.cast_le.mpr hb')
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hq') 2) (by positivity)
        (by positivity)) (he v u).1 (by positivity) (by positivity)).trans
      rw [show e = c*(r*r)+2+(c+2) from rfl,pow_add P (c*(r*r)+2),pow_add P (c*(r*r)),Nat.cast_mul,Nat.cast_mul,Nat.cast_pow P 2]
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at he'
    exact Nat.cast_le.mp he'
  refine ⟨b,hb,?_,κ,hk,fun v i => (hsize v i).trans
    (Nat.pow_le_pow_right ht (Nat.le_add_right _ 4)),?_⟩
  · exact (Nat.mul_le_mul_right _ hb').trans (by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right ht (by unfold matrixCost; omega))
  have hu : ‖abscissa D q x‖ ≤ (P:ℝ)^3 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun v => ?_
    rw [Real.norm_eq_abs,abscissa,abs_div,abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
    refine (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans
      ((D.coeff_bound (hr.trans hr') (by positivity) hx v).trans ?_)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh)
      (by positivity)) (by positivity)).trans (le_of_eq (by ring))
  intro v
  refine (scalar_bound ((D.card hr).trans hr') (hsize v) (by positivity) hu).trans ?_
  change _ ≤ ((P^(e+4):ℕ):ℝ)
  push_cast
  exact le_of_eq (by ring)

end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter
