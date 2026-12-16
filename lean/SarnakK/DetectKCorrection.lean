module

public import SarnakK.DetectKNonlinearPeel

/-! # Tightening at the largest filtration weight seen by a nonlinear row -/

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

variable {ψ : G → ℂ}

theorem positive_pair {V : Submodule ℝ (I → ℝ)} (ht : plane B V)
    (hn : ¬V ≤ LinearMap.ker (form a)) :
    ∃ v : I → ℤ, Short.size B v ∧ Short.row v ∈ V ∧
      ∃ m : ℕ, 0 < m ∧ pairing a v = (m:ℤ) := by
  obtain ⟨v,hv,hm,hp⟩ := ht.active hn
  have hm' := Int.natAbs_pos.mpr hp
  by_cases h : 0 < pairing a v
  · exact ⟨v,hv,hm,_,hm',by omega⟩
  refine ⟨-v,?_,?_,_,hm',?_⟩
  · intro i
    simpa using hv i
  · have he : Short.row (-v) = -Short.row v := by funext i; simp [Short.row]
    rw [he]
    exact V.neg_mem hm
  have he : pairing a (-v) = -pairing a v := by
    simp [pairing]
  omega

structure Correction (S : Scheme C) (d L B : ℕ) (f : ℕ → G) (a : I → ℤ) where
  axis : S.Nonlinear d L B f a
  j : ℕ
  high : 2 ≤ j
  low : j ≤ d
  v : I → ℤ
  short : Short.size B v
  mem : Short.row v ∈ S.V j
  m : ℕ
  pos : 0 < m
  pair : pairing a v = (m:ℤ)
  p : Polynomial ℝ
  degree : p.natDegree ≤ j
  eval : ∀ n : ℕ, C.char a (f n) = p.eval (n:ℝ)
  q : ℕ
  qpos : 0 < q
  qle : q ≤ B
  near : ∀ i, Near (q*(higher p).coeff i) (B/(L:ℝ)^i)
  E : Polynomial ℝ
  R : Polynomial ℝ
  split : Peel L B j m q p E R

theorem correction (h : S.Nonlinear d L B f a) (hw : S.Weight s c B) (hf : f ∈ S.F.poly.H 0) :
    Nonempty (S.Correction d L B f a) := by
  have hd : 2 ≤ d := by
    by_contra! hn
    exact h.active ((S.down (show d+1 ≤ 2 by omega)).trans h.kill)
  let A := (Finset.Icc 2 d).filter fun i => ¬S.V i ≤ LinearMap.ker (form a)
  have hn : A.Nonempty := ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hd⟩,h.active⟩⟩
  let j := A.max' hn
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp (show j ∈ A from A.max'_mem hn)
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
  have hh : S.V (j+1) ≤ LinearMap.ker (form a) := by
    by_cases hjd : j = d
    · rw [hjd]; exact h.kill
    by_contra hn'
    have ht : j+1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hn'⟩
    exact Nat.not_succ_le_self j (A.le_max' _ ht)
  obtain ⟨v,hv,hv',m,hm,he⟩ := positive_pair (hw.short j) hj'
  obtain ⟨p,hp,he'⟩ := S.char_poly hf hh
  obtain ⟨p',hp',he'',hs⟩ := h.small
  have eq : p' = p := PowerPath.on_naturals fun n => (he'' n).symm.trans (he' n)
  subst p'
  obtain ⟨q,hq,hq',hn⟩ := higher_small hs hp'
  obtain ⟨E,R,hER⟩ := peel hj₁ hp hm hq hn
  exact ⟨⟨h,j,hj₁,hj₂,v,hv,hv',m,hm,he,p,hp,he',q,hq,hq',hn,E,R,hER⟩⟩

namespace Correction

variable (A : S.Correction d L B f a)

def left := wavePath C (Short.row A.v) A.E
def right := wavePath C (Short.row A.v) A.R
def corrected (n : ℕ) := (A.left n)⁻¹*f n*(A.right n)⁻¹

include A in
theorem degree_ge : 2 ≤ d := A.high.trans A.low

theorem m_le (hr : Fintype.card I ≤ B) : A.m ≤ B^3 := by
  have hh := pairing_bound hr A.axis.short A.short
  rw [A.pair,Int.natAbs_natCast] at hh
  exact hh.trans (le_of_eq (by ring))

theorem vec : Short.row A.v ∈ S.V 1 := S.down (by have := A.high; omega) A.mem

theorem left_mem (n : ℕ) : A.left n ∈ S.F.H 1 := wave_mem A.vec _ _
theorem right_mem (n : ℕ) : A.right n ∈ S.F.H 1 := wave_mem A.vec _ _

theorem poly (hf : f ∈ S.F.poly.H 0) : A.corrected ∈ S.F.poly.H 0 := by
  have hv : Short.row A.v ∈ S.V (0+A.j) := by simpa using A.mem
  have h₁ : A.left ∈ S.F.poly.H 0 := wave_poly hv A.split.smooth
  have h₂ : A.right ∈ S.F.poly.H 0 := wave_poly hv A.split.degree
  exact (S.F.poly.H _).mul_mem ((S.F.poly.H _).mul_mem ((S.F.poly.H _).inv_mem h₁) hf)
    ((S.F.poly.H _).inv_mem h₂)

theorem formula (hf : f ∈ S.F.poly.H 0) {k : I → ℤ} (hk : S.F.Additive (C.char k)) (n : ℕ) :
    C.char k (A.corrected n) = C.char k (f n) -
      ((pairing k A.v:ℝ)/(A.m:ℝ))*(higher A.p).eval (n:ℝ) := by
  have hh := congrArg (Polynomial.eval (n:ℝ)) A.split.add
  rw [eval_add,eval_mul,eval_C] at hh
  have h₁ := (S.F.H 1).inv_mem (A.left_mem n)
  have h₂ := S.start (value hf n)
  rw [corrected,hk.mul ((S.F.H _).mul_mem h₁ h₂) ((S.F.H _).inv_mem (A.right_mem n)),
    hk.mul h₁ h₂,hk.inv (A.left_mem n),hk.inv (A.right_mem n),left,right,char_wave,char_wave]
  rw [show A.R.eval (n:ℝ) = _ from eq_sub_of_add_eq' hh]
  ring

theorem cut_poly (hf : f ∈ S.F.poly.H 0) :
    A.corrected ∈ A.axis.compatible.cut.F.poly.H 0 := by
  refine A.axis.compatible.mem_poly (A.poly hf) (b := A.p.coeff 0) (c := A.p.coeff 1) ?_
  intro n
  rw [A.formula hf A.axis.compatible.additive,A.pair,Int.cast_natCast,
    div_self (Nat.cast_ne_zero.mpr A.pos.ne'),one_mul,A.eval,higher,
    eval_sub,eval_sub,eval_C,eval_mul,eval_C,eval_X]
  ring

def restrict (D t n : ℕ) := A.corrected (t+D*n)*A.right t

theorem restrict_poly (hf : f ∈ S.F.poly.H 0) (D t : ℕ) :
    A.restrict D t ∈ A.axis.compatible.cut.F.poly.H 0 := by
  have ht : A.right t ∈ A.axis.compatible.cut.F.H 0 := ⟨S.F.start (A.right_mem t),by omega⟩
  exact (A.axis.compatible.cut.F.poly.H _).mul_mem (affine (A.cut_poly hf) t D) (Layers.const ht)

theorem cut_observable (h : S.Observable d c P ψ) :
    A.axis.compatible.cut.Observable d c P ψ := by
  have h₁ {x : G} (hx : x ∈ S.F.H 1) : x ∈ A.axis.compatible.cut.F.H 1 := ⟨hx,by omega⟩
  refine ⟨fun x hx => h.unit x hx.1,fun x hx y hy => h.lip x hx.1 y hy.1,
    fun x hx y hy => h.kernel x hx.1 y hy.1,?_,?_⟩
  · obtain ⟨x,hx,z,hz,he⟩ := h.odd
    exact ⟨x,h₁ hx,z,hz,fun y hy => he y hy.1⟩
  intro M hp v hv hm
  obtain ⟨q,hq,hq',hh⟩ := h.periodic hp v hv hm
  exact ⟨q,hq,hq',period_of_row hm (fun x hx => hh.2.1 _ hx.1)⟩

theorem rank_drop :
    Module.finrank ℝ (A.axis.compatible.cut.V 2) < Module.finrank ℝ (S.V 2) := by
  apply Submodule.finrank_lt_finrank_of_lt
  change S.V 2 ⊓ LinearMap.ker (form a) < S.V 2
  exact lt_of_le_not_ge inf_le_left (fun hh => A.axis.active (hh.trans inf_le_right))

end Correction
end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter
