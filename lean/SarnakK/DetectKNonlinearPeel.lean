module

public import SarnakK.DetectKStrong

/-! # Splitting off the nonlinear part of a scalar obstruction -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators commutatorElement

variable {I : Type} [Fintype I] {r B H L M P T d c s q : ℕ}

open Polynomial Interpolation
variable {j m b : ℕ} {p E R : Polynomial ℝ}

def higher (p : Polynomial ℝ) := p-C (p.coeff 0)-C (p.coeff 1)*X

theorem higher_degree (hj : 2 ≤ j) (hp : p.natDegree ≤ j) : (higher p).natDegree ≤ j :=
  (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le hp (by simp)))
    ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)))

theorem higher_coeff (p : Polynomial ℝ) (i : ℕ) :
    (higher p).coeff i = if 2 ≤ i then p.coeff i else 0 := by
  rw [higher,coeff_sub,coeff_sub,coeff_C,coeff_C_mul,coeff_X]
  by_cases h : i = 0
  · subst i; simp
  by_cases h' : i = 1
  · subst i; simp
  simp [h,Ne.symm h',show 2 ≤ i by omega]

theorem higher_small (h : Small L B d 2 p) (hp : p.natDegree ≤ d) :
    ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ ∀ i, Near (q*(higher p).coeff i) (B/(L:ℝ)^i) := by
  obtain ⟨q,hq,hq',hh⟩ := h
  refine ⟨q,hq,hq',?_⟩
  intro i
  rw [higher_coeff]
  split
  · rename_i hi
    by_cases hi' : i ≤ d
    · exact hh i hi hi'
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),mul_zero]
    exact ⟨0,by simp; positivity⟩
  rw [mul_zero]
  exact ⟨0,by simp; positivity⟩

def rationalPart (j q m : ℕ) (z : ℕ → ℤ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (j+1), C ((z i:ℝ)/(q*m))*X^i

theorem rational_degree (j q m : ℕ) (z : ℕ → ℤ) : (rationalPart j q m z).natDegree ≤ j := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem rational_coeff (z : ℕ → ℤ) {i : ℕ} (hi : i ≤ j) :
    (rationalPart j q m z).coeff i = (z i:ℝ)/(q*m) := by
  rw [rationalPart,finsetSum_coeff]
  simp [coeff_C_mul,coeff_X_pow,hi]

theorem rational_step (hq : 0 < q) (hm : 0 < m) (j b t n : ℕ) (z : ℕ → ℤ) :
    ∃ w : ℤ, (rationalPart j q m z).eval ((t+q*m*b*n:ℕ):ℝ) -
      (rationalPart j q m z).eval (t:ℝ) = (w:ℝ)*b := by
  have hd (i : ℕ) : ∃ a : ℤ, (((t+q*m*b*n:ℕ):ℝ)^i - (t:ℝ)^i) =
      q*m*(b:ℝ)*(a:ℝ) := by
    have hh : (q:ℤ)*m*b ∣ ((t+q*m*b*n:ℕ):ℤ)-(t:ℤ) := by
      exact ⟨n,by push_cast; ring⟩
    obtain ⟨a,ha⟩ := hh.trans (sub_dvd_pow_sub_pow _ _ i)
    exact ⟨a,by exact_mod_cast ha⟩
  choose a ha using hd
  refine ⟨∑ i ∈ Finset.range (j+1), z i*a i,?_⟩
  rw [rationalPart,eval_finsetSum,eval_finsetSum,← Finset.sum_sub_distrib,Int.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_mul,eval_C,eval_C,eval_pow,eval_pow,eval_X,eval_X,← mul_sub,ha,Int.cast_mul]
  field_simp

structure Peel (L B j m q : ℕ) (p E R : Polynomial ℝ) : Prop where
  smooth : E.natDegree ≤ j
  degree : R.natDegree ≤ j
  add : E+R = C (m:ℝ)⁻¹*higher p
  small : ∀ i, |E.coeff i| ≤ B/(L:ℝ)^i
  step : ∀ b t n : ℕ, ∃ w : ℤ,
    R.eval ((t+q*m*b*n:ℕ):ℝ) - R.eval (t:ℝ) = (w:ℝ)*b

theorem peel (hj : 2 ≤ j) (hp : p.natDegree ≤ j) (hm : 0 < m)
    (hq : 0 < q) (hh : ∀ i, Near (q*(higher p).coeff i) (B/(L:ℝ)^i)) :
    ∃ E R, Peel L B j m q p E R := by
  choose z hz using hh
  let R := rationalPart j q m z
  let E := C (m:ℝ)⁻¹*higher p - R
  have hR := rational_degree j q m z
  have hE : E.natDegree ≤ j := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (higher_degree hj hp)) hR)
  refine ⟨E,R,hE,hR,sub_add_cancel _ _,?_,fun b t n => rational_step hq hm j b t n z⟩
  intro i
  by_cases hi : i ≤ j
  · have he : E.coeff i = (q*(higher p).coeff i-z i)/(q*(m:ℝ)) := by
      rw [show E = C (m:ℝ)⁻¹*higher p - rationalPart j q m z from rfl,coeff_sub,
        coeff_C_mul,rational_coeff z hi]
      field_simp
    rw [he,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ q*m)]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.mul_pos hq hm)).trans (hz i)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : E.natDegree < i),abs_zero]
  positivity

theorem diff_degree (hp : p.natDegree ≤ j+1) :
    (taylor 1 p-p).natDegree ≤ j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have ht : (hasseDeriv i p).natDegree ≤ 0 := (natDegree_hasseDeriv_le _ _).trans (by omega)
  rw [coeff_sub,taylor_coeff,eval_range ht]
  simp [hasseDeriv_coeff]

namespace Scheme

variable {G : Type} [Group G] {C : Model G I} {S : Scheme C}
    {x y z : G} {a : I → ℤ} {w : I ⊕ I → ℤ} {f : ℕ → G}
    {D : Chart (S.V 1) (S.V 2) B H}

variable {i : ℕ} {v : I → ℝ}

def wavePath (C : Model G I) (v : I → ℝ) (p : Polynomial ℝ) (n : ℕ) :=
  C.log.symm (p.eval (n:ℝ) • v)

omit [Fintype I] in
theorem wave_mul (C : Model G I) (v : I → ℝ) (p u : Polynomial ℝ) (n : ℕ) :
    wavePath C v p n * wavePath C v u n = wavePath C v (p+u) n := by
  rw [wavePath,wavePath,wavePath,C.exp_add,eval_add]

omit [Fintype I] in
theorem wave_mem (hv : v ∈ S.V i) (p : Polynomial ℝ) (n : ℕ) :
    wavePath C v p n ∈ S.F.H i := S.exp_mem.mpr ((S.V i).smul_mem _ hv)

omit [Fintype I] in
theorem wave_poly (hv : v ∈ S.V (i+j)) (hp : p.natDegree ≤ j) :
    wavePath C v p ∈ S.F.poly.H i := by
  induction j generalizing i p with
  | zero =>
    have he : wavePath C v p = fun _ => C.log.symm (p.coeff 0 • v) := by
      funext n
      rw [wavePath,eval_range hp]
      simp
    rw [he]
    exact Layers.const (S.exp_mem.mpr ((S.V i).smul_mem _ hv))
  | succ j ih =>
    apply Layers.of_delta (wave_mem (S.down (Nat.le_add_right _ _) hv) p)
    have he : Layers.delta 1 (wavePath C v p) = wavePath C v (taylor 1 p-p) := by
      funext n
      simp only [Layers.delta,Layers.shift,Pi.mul_apply,Pi.inv_apply,wavePath,← C.exp_neg,
        ← neg_smul,C.exp_add,eval_sub,taylor_eval,Nat.cast_add,Nat.cast_one]
      rw [sub_eq_add_neg]
    rw [he]
    exact ih (S.down (by omega) hv) (diff_degree hp)

theorem char_wave {v : I → ℤ} (a : I → ℤ) (p : Polynomial ℝ) (n : ℕ) :
    C.char a (wavePath C (Short.row v) p n) = p.eval (n:ℝ)*pairing a v := by
  rw [Model.char,wavePath,Equiv.apply_symm_apply,map_smul,smul_eq_mul,pairing_eq]

end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter
