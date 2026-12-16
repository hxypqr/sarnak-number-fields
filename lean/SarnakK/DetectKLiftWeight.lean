module

public import SarnakK.DetectKWitness

/-! # The rational geometry and periods of square and tightened filtrations -/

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
open PolynomialSpace.Horizontal

structure Weight (S : Scheme C) (s c B : ℕ) : Prop where
  bounds : C.Bounds c B
  short : ∀ i, plane B (S.V i)
  stop : S.F.H (s+1) = ⊥

theorem Weight.mono (h : S.Weight s c B) (hp : B ≤ P) (hc : c ≤ d) : S.Weight s d P :=
  ⟨h.bounds.mono hp hc,fun i => (h.short i).mono hp,h.stop⟩

theorem Weight.cut (h : S.Weight s c B) (hr : Fintype.card I ≤ r) (ha : Short.size B a)
    (hk : S.Compatible a) : hk.cut.Weight s c (B^(r+5)) := by
  have hb : B ≤ B^(r+5) := Nat.le_self_pow (by omega) _
  refine ⟨h.bounds.mono hb le_rfl,?_,?_⟩
  · intro i
    change plane _ (if 2 ≤ i then S.V i ⊓ LinearMap.ker (form a) else S.V i)
    split
    · exact ((h.short i).cut hr ha).mono (cut_bound h.bounds.two le_rfl)
    exact (h.short i).mono hb
  apply bot_unique
  intro x hx
  exact (h.stop.le : S.F.H (s+1) ≤ ⊥) hx.1

theorem pair_short {V W : Submodule ℝ (I → ℝ)} (hl : W ≤ V) (hv : plane B V) (hw : plane B W) :
    plane B (pairPlane V W) := by
  let U := pairPlane V W
  let Z := Submodule.span ℝ (Short.row '' {v | Short.size B v ∧ Short.row v ∈ U})
  let diag : (I → ℝ) →ₗ[ℝ] (I ⊕ I → ℝ) :=
    { toFun v := Sum.elim v v
      map_add' := by intro v w; funext i; cases i <;> rfl
      map_smul' := by intro a v; funext i; cases i <;> rfl }
  let vert : (I → ℝ) →ₗ[ℝ] (I ⊕ I → ℝ) :=
    { toFun v := Sum.elim v 0
      map_add' := by intro v w; funext i; cases i <;> simp
      map_smul' := by intro a v; funext i; cases i <;> simp }
  have hd : V.map diag ≤ Z := by
    conv_lhs => rw [← hv.eq,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨v,hv',rfl⟩,rfl⟩
    refine Submodule.subset_span ⟨Sum.elim v v,⟨?_,?_⟩,?_⟩
    · rintro (i|i) <;> exact hv'.1 i
    · exact ⟨hv'.2,hv'.2,by change Short.row v-Short.row v ∈ W; simp⟩
    funext i
    cases i <;> rfl
  have ht : W.map vert ≤ Z := by
    conv_lhs => rw [← hw.eq,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨v,hv',rfl⟩,rfl⟩
    refine Submodule.subset_span ⟨Sum.elim v 0,⟨?_,?_⟩,?_⟩
    · rintro (i|i)
      · exact hv'.1 i
      simp
    · have he : Short.row (Sum.elim v (0:I → ℤ)) ∘ Sum.inr = (0:I → ℝ) := by
        funext i
        simp [Short.row]
      refine ⟨hl hv'.2,?_,?_⟩
      · rw [he]
        exact V.zero_mem
      rw [he,sub_zero]
      exact hv'.2
    funext i
    cases i <;> simp [Short.row,vert]
  intro u hu
  have he : diag (u ∘ Sum.inr) + vert (u ∘ Sum.inl-u ∘ Sum.inr) = u := by
    funext i
    cases i <;> simp [diag,vert]
  rw [← he]
  exact Z.add_mem (hd ⟨_,hu.2.1,rfl⟩) (ht ⟨_,hu.2.2,rfl⟩)

theorem Weight.square (h : S.Weight s c B) : S.square.Weight s (c*2) B := by
  refine ⟨h.bounds.double,fun i => pair_short (S.down (Nat.le_succ _)) (h.short _) (h.short _),?_⟩
  apply bot_unique
  rintro ⟨x,y⟩ hx
  change (x,y) ∈ S.F.square.H (max (s+1) 1) at hx
  rw [max_eq_left (by omega)] at hx
  have h₁ : x ∈ S.F.H (s+1) := hx.1
  have h₂ : y ∈ S.F.H (s+1) := hx.2.1
  rw [h.stop,Subgroup.mem_bot] at h₁ h₂
  rw [Subgroup.mem_bot,h₁,h₂]
  rfl

variable {ψ : G → ℂ} {u v : I → ℝ} {i : ℕ}

def periods (S : Scheme C) (ψ : G → ℂ) : Subgroup G where
  carrier := {b | b ∈ S.F.H 1 ∧ (∀ x ∈ S.F.H 1, ψ (x*b) = ψ x) ∧
    ∀ a : I → ℤ, S.F.Additive (C.char a) → ∃ z : ℤ, C.char a b = z}
  one_mem' := ⟨(S.F.H 1).one_mem,by simp,fun _ h => ⟨0,by rw [h.one,Int.cast_zero]⟩⟩
  mul_mem' := by
    rintro b b' ⟨hb,hb',hp⟩ ⟨hc,hc',hq⟩
    refine ⟨(S.F.H _).mul_mem hb hc,?_,?_⟩
    · intro x hx
      rw [← mul_assoc,hc' _ ((S.F.H _).mul_mem hx hb),hb' _ hx]
    intro a ha
    obtain ⟨z,hz⟩ := hp _ ha
    obtain ⟨w,hw⟩ := hq _ ha
    exact ⟨z+w,by rw [ha.mul hb hc,hz,hw,Int.cast_add]⟩
  inv_mem' := by
    rintro b ⟨hb,hb',hp⟩
    refine ⟨(S.F.H _).inv_mem hb,?_,?_⟩
    · intro x hx
      simpa only [inv_mul_cancel_right] using
        (hb' _ ((S.F.H _).mul_mem hx ((S.F.H _).inv_mem hb))).symm
    intro a ha
    obtain ⟨z,hz⟩ := hp _ ha
    exact ⟨-z,by rw [ha.inv hb,hz,Int.cast_neg]⟩

theorem period_of_row {v : I → ℤ} (hv : Short.row v ∈ S.V 1)
    (hp : ∀ x ∈ S.F.H 1, ψ (x*C.log.symm ((q:ℝ) • Short.row v)) = ψ x) :
    C.log.symm ((q:ℝ) • Short.row v) ∈ S.periods ψ := by
  refine ⟨S.exp_mem.mpr ((S.V 1).smul_mem _ hv),hp,?_⟩
  intro a _
  exact ⟨(q:ℤ)*pairing a v,by
    rw [Model.char,Equiv.apply_symm_apply,map_smul,smul_eq_mul,← pairing_eq,
      Int.cast_mul,Int.cast_natCast]⟩

theorem period_multiple {v : I → ℝ} (h : C.log.symm ((q:ℝ) • v) ∈ S.periods ψ) (hp : q ∣ P) :
    C.log.symm ((P:ℝ) • v) ∈ S.periods ψ := by
  obtain ⟨m,rfl⟩ := hp
  rw [Nat.cast_mul,mul_comm,mul_smul,C.exp_nat]
  exact (S.periods ψ).pow_mem h _

def Eigen (S : Scheme C) (ψ : G → ℂ) (x : G) (z : ℂ) :=
  ∀ y ∈ S.F.H 1, ψ (x*y) = z*ψ y

structure Observable (S : Scheme C) (d c B : ℕ) (ψ : G → ℂ) : Prop where
  unit : ∀ x ∈ S.F.H 1, ‖ψ x‖ ≤ 1
  lip : ∀ x ∈ S.F.H 1, ∀ y ∈ S.F.H 1, ‖ψ x - ψ y‖ ≤ (B:ℝ)*‖C.log (x*y⁻¹)‖
  kernel : ∀ x ∈ S.F.H (d+1), ∀ y ∈ S.F.H 1, ψ (x*y) = ψ y
  odd : ∃ x ∈ S.F.H 1, ∃ z : ℂ, z ≠ 1 ∧ S.Eigen ψ x z
  periodic : ∀ {P : ℕ}, B ≤ P → ∀ v : I → ℤ, Short.size P v → Short.row v ∈ S.V 1 →
    ∃ q : ℕ, 0 < q ∧ q ≤ P^c ∧ C.log.symm ((q:ℝ) • Short.row v) ∈ S.periods ψ

structure Strong (S : Scheme C) (d : ℕ) (ψ : G → ℂ) : Prop where
  all : ∀ x ∈ S.F.H d, ∃ z : ℂ, ‖z‖ = 1 ∧ S.Eigen ψ x z
  odd : ∃ x ∈ S.F.H d, ∃ z : ℂ, z ≠ 1 ∧ S.Eigen ψ x z

theorem Observable.mono (h : S.Observable d c B ψ) (hp : B ≤ P) (hc : c ≤ s) (hb : 0 < P) :
    S.Observable d s P ψ := by
  refine ⟨h.unit,?_,h.kernel,h.odd,?_⟩
  · intro x hx y hy
    exact (h.lip x hx y hy).trans (by gcongr)
  intro N hn v hv hw
  obtain ⟨q,hq,hq',hh⟩ := h.periodic (hp.trans hn) v hv hw
  exact ⟨q,hq,hq'.trans (Nat.pow_le_pow_right (hb.trans_le hn) hc),hh⟩

end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter
