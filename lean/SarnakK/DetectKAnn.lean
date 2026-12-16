module

public import SarnakK.DetectKInitialPath

/-! # Short separating characters of rational planes -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators commutatorElement

variable {I : Type} [Fintype I] {r B H L M P T d c s q : ℕ}

variable {V W : Submodule ℝ (I → ℝ)} {v k : I → ℤ}

def ann (V : Submodule ℝ (I → ℝ)) : Submodule ℝ (I → ℝ) where
  carrier := {x | ∀ y ∈ V, dot x y = 0}
  zero_mem' := by intro y _; simp [dot]
  add_mem' := by
    intro x x' hx hx' y hy
    rw [show dot (x+x') y = dot x y + dot x' y by
      simp only [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib],hx y hy,hx' y hy,add_zero]
  smul_mem' := by
    intro t x hx y hy
    rw [show dot (t • x) y = t * dot x y by
      simp only [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum],hx y hy,mul_zero]

def dualHeight (r B : ℕ) := B^((r+5)^r)

theorem ann_short (hr : Fintype.card I ≤ r) (hb : 2 ≤ B) (hv : plane B V) :
    plane (dualHeight r B) (ann V) := by
  suffices aux : ∀ n : ℕ, ∀ U : Submodule ℝ (I → ℝ), ann V ≤ U →
      Module.finrank ℝ U ≤ n → plane (B^((r+5)^(r-n))) U →
      plane (dualHeight r B) (ann V) by
    refine aux r ⊤ le_top ?_ ?_
    · simpa using hr
    · exact Short.top _ (by positivity)
  intro n
  induction n with
  | zero =>
    intro U hu hn hp
    have eq : ann V = U := Submodule.eq_of_le_of_finrank_le hu (hn.trans (Nat.zero_le _))
    rw [eq]
    exact hp
  | succ n ih =>
    intro U hu hn hp
    by_cases h : U ≤ ann V
    · rw [le_antisymm hu h]
      exact hp.mono (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega)
        (Nat.sub_le _ _)))
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp h
    have ht : ∃ k, Short.size B k ∧ Short.row k ∈ V ∧ form k x ≠ 0 := by
      by_contra! he
      apply hx'
      intro y hy
      rw [← hv.eq] at hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k,hk,rfl⟩ := hy
        simpa only [dot,Short.row,mul_comm] using
          (show ∑ i, (k i:ℝ)*x i = 0 from he k hk.1 hk.2)
      | zero => simp [dot]
      | add a b _ _ ha hb =>
        simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib] at *
        rw [ha,hb,add_zero]
      | smul a b _ h =>
        rw [show dot x (a • b) = a*dot x b by
          simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm],h,mul_zero]
    obtain ⟨k,hk,hv',hne⟩ := ht
    let U' := U ⊓ LinearMap.ker (form k)
    have hlt : U' < U := lt_of_le_not_ge inf_le_left (fun h' => hne (h' hx).2)
    have hq : ann V ≤ U' := by
      intro z hz
      refine ⟨hu hz,LinearMap.mem_ker.mpr ?_⟩
      change (∑ i, (k i:ℝ)*z i) = 0
      simpa only [dot,Short.row,mul_comm] using hz _ hv'
    by_cases hw : r ≤ n
    · exact ih U hu ((Submodule.finrank_le U).trans (by simpa using hr.trans hw))
        (by simpa only [Nat.sub_eq_zero_of_le hw,Nat.sub_eq_zero_of_le (show r ≤ n+1 by omega)]
          using hp)
    have h₁ : B ≤ B^((r+5)^(r-(n+1))) := Nat.le_self_pow (by positivity) _
    apply ih U' hq (Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le hn))
    rw [show r-n = r-(n+1)+1 by omega,pow_succ (r+5),pow_mul]
    exact (hp.cut hr hk).mono (cut_bound (hb.trans h₁) h₁)

theorem separate (hr : Fintype.card I ≤ r) (hb : 2 ≤ B) (hw : plane B W)
    (hv : Short.row v ∉ W) :
    ∃ k, Short.size (dualHeight r B) k ∧ W ≤ LinearMap.ker (form k) ∧ pairing k v ≠ 0 := by
  have hn : W.mkQ (Short.row v) ≠ 0 := by simpa using hv
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℝ hn
  let x := fun i => φ (W.mkQ (Pi.single i 1))
  have hd (y : I → ℝ) : dot x y = φ (W.mkQ y) := by
    have he : ∑ i, y i • (Pi.single i 1 : I → ℝ) = y := by
      funext i
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
    conv_rhs => rw [← he,map_sum,map_sum]
    simp only [dot,x,map_smul,smul_eq_mul,mul_comm]
  have hx : x ∈ ann W := by
    intro y hy
    rw [hd,show W.mkQ y = 0 by simpa using hy,map_zero]
  have h : ¬ann W ≤ LinearMap.ker (form v) := by
    intro h
    apply hφ
    rw [← hd]
    simpa only [dot,Short.row,mul_comm] using
      (show ∑ i, (v i:ℝ)*x i = 0 from h hx)
  obtain ⟨k,hk,hw',hh⟩ := (ann_short hr hb hw).active h
  refine ⟨k,hk,fun y hy => LinearMap.mem_ker.mpr (hw' y hy),?_⟩
  simpa only [pairing,mul_comm] using hh

end SarnakK.PrimeTransfer.MarkWave.OneParameter
