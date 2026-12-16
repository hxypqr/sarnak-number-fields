module

public import SarnakK.DetectKTopComponent
public import SarnakK.DetectKNormalizePath
public import SarnakK.DetectKSeries

/-! # Selecting a joint vertical frequency with quantitative complexity -/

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

open AddCircle Vertical MeasureTheory
local notation "𝕋" => AddCircle (1:ℝ)

theorem Large.raise {g : ℕ → ℂ} (h : Large L B g) (hb : 0 < B) (hM : B ≤ M) :
    Large L M g := (inv_anti₀ (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr hM)).trans h

theorem fourier_ne {m : ℤ} (hm : m ≠ 0) :
    fourier m ((((1/2:ℝ)/(m:ℝ)):ℝ):𝕋) ≠ 1 := by
  intro hw
  rw [← fourier_linear,mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hm)] at hw
  have hh := circle_norm_le (((1/2:ℝ):𝕋))
  rw [hw,sub_self,norm_zero,norm_coe_eq_abs_iff _ one_ne_zero |>.mpr (by norm_num)] at hh
  norm_num at hh

namespace Scheme
variable {ψ : G → ℂ} {v : I → ℝ} {k : ℤ}
variable {Z : Type} [Fintype Z] [Nonempty Z]

theorem Observable.select (h : S.Observable d c B ψ) (hv : S.Direction d P ψ v)
    (hf : ∀ n, f n ∈ S.F.H 1) (hL : 0 < L)
    (hm : 4 ≤ M) (hM : B*P ≤ M) (hh : Large L M (ψ ∘ f)) :
    ∃ k : ℤ, k.natAbs < M^6 ∧ Large L (M^8) (Scheme.component C v k ψ ∘ f) := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let g (z : Fin L) := Scheme.profile C v ψ (f z.val)
  let F := fun t => 𝔼 z, g z t
  have hg (z : Fin L) : Good (B*P) (g z) := h.profile hv (hf _)
  have hF : Good (B*P) F := by
    constructor
    · intro i x n
      simp only [F,(hg _).lattice]
    intro x y
    unfold F
    rw [← Finset.expect_sub_distrib]
    apply Periodic.avg_norm
    intro z
    exact (hg z).lip _ _
  have he : (M:ℝ)⁻¹ ≤ ‖F 0‖ := by
    simpa only [F,g,profile_zero,Large,mean,Function.comp_def] using hh
  obtain ⟨k,hk,hk'⟩ := hF.select () hm hM he
  let a := (Fintype.card (Fin L):ℂ)⁻¹
  have ht : trace () F 0 = fun t => ∑ z, a*trace () (g z) 0 t := by
    funext t
    simp only [trace,F,Fintype.expect_eq_sum_div_card,← Finset.mul_sum,a,div_eq_inv_mul]
  rw [project,ht,complex_sum _ _ _ (fun z => (hg z).continuous _ _)] at hk'
  refine ⟨k,hk,?_⟩
  simpa only [Large,mean,Nat.cast_pow,g,Function.comp_apply,Scheme.component,project,a,
    Fintype.expect_eq_sum_div_card,← Finset.mul_sum,div_eq_inv_mul] using hk'

theorem Observable.spectrum {J : Type} [Fintype J] (h : S.Observable d c B ψ)
    (u : J → I → ℝ) (hv : ∀ j, S.Direction d P ψ (u j)) (hf : ∀ n, f n ∈ S.F.H 1)
    (hL : 0 < L) (hm : 4 ≤ M) (hM : B*P ≤ M) (hh : Large L M (ψ ∘ f)) (A : Finset J) :
    ∃ (k : J → ℤ) (χ : G → ℂ), Short.size (budget M A.card) k ∧ S.Observable d c B χ ∧
      Large L (budget M A.card) (χ ∘ f) ∧ (∀ j, S.Direction d P χ (u j)) ∧
      ∀ j ∈ A, S.Frequency χ (u j) (k j) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,ψ,by intro i; simp,h,by simpa [budget] using hh,hv,by simp⟩
  | @insert j A hj ih =>
    obtain ⟨k,χ,hk,hχ,hl,hd,he⟩ := ih
    have hb := budget_ge (M := M) A.card
    obtain ⟨l,hl',hs⟩ := hχ.select (hd j) hf hL (hm.trans hb) (hM.trans hb) hl
    rw [Finset.card_insert_of_notMem hj,budget_step]
    refine ⟨Function.update k j l,_,?_,hχ.component (hd j) l,hs,
      fun i => ⟨(hd i).mem,(hd i).norm,component_period (hd j) l (hd i).periodic⟩,?_⟩
    · intro i
      by_cases hi : i = j
      · rw [hi,Function.update_self]
        exact hl'.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
      rw [Function.update_of_ne hi]
      exact (hk i).trans (Nat.le_self_pow (by decide) _)
    intro i hi
    by_cases heq : i = j
    · rw [heq,Function.update_self]
      exact hχ.component_frequency (hd j) l
    rw [Function.update_of_ne heq]
    exact hχ.component_preserve (hd j) l (hd i).mem
      (he i (by simpa only [Finset.mem_insert,heq,false_or] using hi))

theorem Observable.congr_left (h : S.Observable d c B ψ)
    (hy : y ∈ S.F.H 1) (hx : x*y⁻¹ ∈ S.F.H (d+1)) (hz : z ∈ S.F.H 1) :
    ψ (x*z) = ψ (y*z) := by
  exact h.congr ((S.F.H _).mul_mem hy hz)
    (by rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]; exact hx)

theorem Observable.exp_mul (h : S.Observable d c B ψ)
    {u v : I → ℝ} (hu : u ∈ S.V d) (hv : v ∈ S.V d) (hx : x ∈ S.F.H 1) :
    ψ (C.log.symm ((u+v))*x) = ψ (C.log.symm u*(C.log.symm v*x)) := by
  have ht := S.F.start (S.exp_mem.mpr ((S.V d).add_mem hu hv))
  have ha := S.exp_mem.mpr hu
  have hb := S.start (S.exp_mem.mpr hv)
  rw [← mul_assoc]
  symm
  exact h.congr_left (S.start ht)
    (S.congr_of_log ((S.F.H 1).mul_mem (S.start ha) hb) ht
      (by simpa only [Equiv.apply_symm_apply] using S.log_mul ha hb)) hx

def directions {V W : Submodule ℝ (I → ℝ)} (D : Chart V W B H) (q : ℕ) (v : D.S) :=
  (q:ℝ) • Short.row v.val

theorem Observable.full_eigen (h : S.Observable d c B ψ)
    (D : Chart (S.V d) (S.V (d+1)) B H) (hq : 0 < q) {k : D.S → ℤ}
    (hk : ∀ v, S.Frequency ψ (directions D q v) (k v)) (hx : x ∈ S.F.H d) :
    S.Eigen ψ x (fourier 1 ((form k (fun v => D.coeff v (C.log x)/q) : ℝ):𝕋)) := by
  let _ : DecidableEq D.S := fun _ _ => Classical.propDecidable _
  let F (t : D.S → ℝ) := ∑ v : D.S, t v • directions D q v
  have hd (v : D.S) : directions D q v ∈ S.V d := (S.V d).smul_mem (q:ℝ) (D.mem v)
  have hF (t : D.S → ℝ) : F t ∈ S.V d := (S.V d).sum_mem fun v _ => (S.V d).smul_mem _ (hd v)
  intro y hy
  have ht (v : D.S) : Axis v (k v) (fun t => ψ (C.log.symm (F t)*y)) := by
    intro t a
    have he : F (t+Pi.single v a) = a • directions D q v + F t := by
      simp [F,Pi.add_apply,add_smul,Finset.sum_add_distrib,Pi.single_apply,ite_smul,add_comm]
    dsimp only
    rw [he,h.exp_mul ((S.V d).smul_mem _ (hd v)) (hF t) hy]
    exact hk v a _ ((S.F.H _).mul_mem (S.start (S.exp_mem.mpr (hF t))) hy)
  let t := fun v : D.S => D.coeff v (C.log x)/q
  have he : F t = D.project (C.log x) := by
    apply Finset.sum_congr rfl
    intro v _
    rw [directions,smul_smul,show t v * q = D.coeff v (C.log x) from
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne')]
  rw [h.congr_left (S.start (S.exp_mem.mpr (hF t))) (S.congr_of_log hx
    (S.exp_mem.mpr (hF t)) (by rw [Equiv.apply_symm_apply,he]; exact D.decompose ((S.mem _ _).mp hx))) hy]
  simpa only [show F 0 = 0 by simp [F],C.exp_zero,one_mul] using eigen ht t

theorem Observable.strong (h : S.Observable d c B ψ)
    (D : Chart (S.V d) (S.V (d+1)) B H) (hq : 0 < q) {k : D.S → ℤ}
    (hk : ∀ v, S.Frequency ψ (directions D q v) (k v)) (hn : k ≠ 0) :
    S.Strong d ψ := by
  constructor
  · intro x hx
    exact ⟨_,by rw [fourier_apply,Circle.norm_coe],h.full_eigen D hq hk hx⟩
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hn
  let t := (1/2:ℝ)/(k v:ℝ)
  exact ⟨_,S.exp_mem.mpr ((S.V d).smul_mem t ((S.V d).smul_mem _ (D.mem v))),
    _,fourier_ne hv,hk v t⟩

theorem Observable.reduce (h : S.Observable (d+1) c B ψ)
    (D : Chart (S.V (d+1)) (S.V (d+2)) B H) (hq : 0 < q)
    (hk : ∀ v, S.Frequency ψ (directions D q v) 0) : S.Observable d c B ψ := by
  refine ⟨h.unit,h.lip,?_,h.odd,h.periodic⟩
  intro x hx y hy
  have ht := h.full_eigen D hq (k := 0) hk hx y hy
  have he (t : D.S → ℝ) : form 0 t = 0 := by
    change (∑ v : D.S, ((0 : D.S → ℤ) v:ℝ)*t v) = 0
    simp
  simpa [he] using ht

def spectrumCost (c r : ℕ) := (c*r+2)*8^r

theorem spectrum_tower (c : ℕ) {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => spectrumCost c (u n)) :=
  (((TowerBound.const c).mul hu).add (TowerBound.const 2)).mul ((TowerBound.const 8).variable_pow hu)

theorem select_top (hw : S.Weight s c B) (h : S.Observable d c B ψ)
    (hf : f ∈ S.F.poly.H 0) (hL : 0 < L) (hb : 4 ≤ B) (hr : Fintype.card I ≤ r)
    (hd : 0 < d) (hh : Large L B (ψ ∘ f)) :
    ∃ D : Chart (S.V d) (S.V (d+1)) B (dualHeight r B),
      ∃ q : ℕ, 0 < q ∧ q ≤ B^(c*r) ∧
      ∃ (k : D.S → ℤ) (χ : G → ℂ), Short.size (B^spectrumCost c r) k ∧
        S.Observable d c B χ ∧ Large L (B^spectrumCost c r) (χ ∘ f) ∧
        ∀ v, S.Frequency χ (directions D q v) (k v) := by
  obtain ⟨D⟩ := chart hr hw.bounds.two (S.down (Nat.le_succ d)) (hw.short _) (hw.short _)
  obtain ⟨q,hq,hq',hp⟩ := common_period h hr (by omega) hd D
  let P := B^(c*r+1)
  let M := B^(c*r+2)
  have hv (v : D.S) : S.Direction d P ψ (directions D q v) := by
    refine ⟨(S.V d).smul_mem _ (D.mem v),?_,hp v⟩
    rw [directions,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    unfold P
    rw [pow_succ,Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.mpr hq') (row_norm (D.small _ v.property)) (norm_nonneg _) (by positivity)
  have hM : B ≤ M := Nat.le_self_pow (by omega) _
  obtain ⟨k,χ,hk,hχ,hl,_,he⟩ := h.spectrum (directions D q) hv
    (fun n => S.start (Layers.value hf n)) hL (hb.trans hM)
    (by unfold M P; rw [pow_succ' B (c*r+1)]) (hh.raise (by omega) hM) Finset.univ
  have heq : B^spectrumCost c r = budget M r := by rw [spectrumCost,pow_mul]; rfl
  have hh' := budget_mono (M := M) (n := (Finset.univ : Finset D.S).card) (by omega)
    (by simpa using D.card hr)
  rw [heq]
  exact ⟨D,q,hq,hq',k,χ,fun i => (hk i).trans hh',hχ,hl.raise
    (lt_of_lt_of_le (by omega : 0 < M) (budget_ge _)) hh',fun i => he i (Finset.mem_univ _)⟩

end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter
