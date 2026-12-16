module

public import SarnakK.DetectKMatrixBounds
public import SarnakK.DetectKSquareSignal

/-! # Reduction into a bounded logarithmic fundamental region -/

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
variable {ψ : G → ℂ} {i j : ℕ} {u : I → ℝ}

def Period (S : Scheme C) (ψ : G → ℂ) (q : ℕ) (u : I → ℝ) :=
  C.log.symm ((q:ℝ) • u) ∈ S.periods ψ

theorem common_period (h : S.Observable d c B ψ) (hr : Fintype.card I ≤ r) (hb : 0 < B)
    (hi : 1 ≤ i) (D : Chart (S.V i) (S.V (i+1)) B H) :
    ∃ q : ℕ, 0 < q ∧ q ≤ B^(c*r) ∧ ∀ v : D.S, S.Period ψ q (Short.row v.val) := by
  rw [pow_mul]
  apply common (D.card hr) (pow_pos hb c)
  · intro v
    exact h.periodic le_rfl _ (D.small _ v.property) (S.down hi (D.mem v))
  exact fun _ _ _ hp hd => period_multiple hp hd

theorem Period.integer (hp : S.Period ψ q u) (z : ℤ) :
    C.log.symm (((z:ℝ)*q) • u) ∈ S.periods ψ := by
  rw [mul_smul]
  cases z with
  | ofNat n =>
    change C.log.symm (((n:ℤ):ℝ) • (q:ℝ) • u) ∈ S.periods ψ
    rw [Int.cast_natCast,C.exp_nat]
    exact (S.periods ψ).pow_mem hp n
  | negSucc n =>
    rw [Int.cast_negSucc,neg_smul,C.exp_neg,C.exp_nat]
    exact (S.periods ψ).inv_mem ((S.periods ψ).pow_mem hp _)

theorem coeff_mul (D : Chart (S.V i) (S.V (i+1)) B H) (v : D.S)
    (_hi : 0 < i) (hx : x ∈ S.F.H i) (hy : y ∈ S.F.H i) :
    D.coeff v (C.log (x*y)) = D.coeff v (C.log x)+D.coeff v (C.log y) := by
  have he := D.coeff_zero v (S.log_mul hx (S.start hy))
  rwa [map_sub,map_add,sub_eq_zero] at he

theorem period_product (D : Chart (S.V i) (S.V (i+1)) B H)
    (hi : 0 < i) (hp : ∀ v : D.S, S.Period ψ q (Short.row v.val)) (t : D.S → ℤ) :
    ∃ b ∈ S.periods ψ, b ∈ S.F.H i ∧
      ∀ v : D.S, D.coeff v (C.log b) = (t v:ℝ)*q := by
  have aux (A : Finset D.S) :
      ∃ b ∈ S.periods ψ, b ∈ S.F.H i ∧
        ∀ v : D.S, D.coeff v (C.log b) = if v ∈ A then (t v:ℝ)*q else 0 := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1,(S.periods ψ).one_mem,(S.F.H _).one_mem,by simp [C.one]⟩
    | @insert u A hu ih =>
      obtain ⟨b,hb,hb',he⟩ := ih
      have ht := (hp u).integer (t u)
      have ht' := S.exp_mem.mpr ((S.V i).smul_mem ((t u:ℝ)*q) (D.mem u))
      refine ⟨_,(S.periods ψ).mul_mem ht hb,(S.F.H _).mul_mem ht' hb',?_⟩
      intro v
      rw [coeff_mul D v hi ht' hb',Equiv.apply_symm_apply,map_smul,smul_eq_mul,D.coeff_basis,he]
      by_cases hv : v = u
      · subst v
        simp [hu]
      simp [hv,Ne.symm hv]
  simpa using aux Finset.univ

def tileCost (c r n : ℕ) := (c*r+2)*c^n

theorem tile_pos (hc : 0 < c) (r n : ℕ) : 0 < tileCost c r n := by
  unfold tileCost
  positivity

theorem tile_tower (c n : ℕ) {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun i => tileCost c (u i) n) :=
  (((TowerBound.const c).mul hu).add (TowerBound.const 2)).mul (TowerBound.const _)

theorem tile_layer (D : Chart (S.V i) (S.V (i+1)) B H)
    (hr : Fintype.card I ≤ r) (hr' : r ≤ B) (hi : 0 < i)
    (hq : 0 < q) (hq' : q ≤ B^(c*r))
    (hp : ∀ v : D.S, S.Period ψ q (Short.row v.val)) (hx : x ∈ S.F.H i) :
    ∃ b ∈ S.periods ψ, b ∈ S.F.H i ∧ ∃ z ∈ S.F.H i,
      z⁻¹*(x*b) ∈ S.F.H (i+1) ∧ ‖C.log z‖ ≤ ((B^(c*r+2):ℕ):ℝ) ∧
      ∀ v : D.S, |D.coeff v (C.log z)/q| ≤ 1 ∧
        ∃ n : ℤ, D.coeff v (C.log z)/q = D.coeff v (C.log x)/q-n := by
  let t := fun v : D.S => D.coeff v (C.log x)/q
  obtain ⟨b,hb,hb',he⟩ := period_product D hi hp (fun v => -⌊t v⌋)
  have hcoeff (v : D.S) : D.coeff v (C.log (x*b)) = q*Int.fract (t v) := by
    rw [coeff_mul D v hi hx hb',he,Int.cast_neg,Int.fract]
    unfold t
    field_simp
    ring
  let y := D.project (C.log (x*b))
  have hy : y ∈ S.V i := (S.V i).sum_mem fun v _ => (S.V i).smul_mem _ (D.mem v)
  let z := C.log.symm y
  have hz : z ∈ S.F.H i := S.exp_mem.mpr hy
  have hz' : C.log z = y := C.log.apply_symm_apply _
  have hh := D.decompose ((S.mem _ _).mp ((S.F.H _).mul_mem hx hb'))
  refine ⟨b,hb,hb',z,hz,S.F.right hz (S.congr_of_log ((S.F.H _).mul_mem hx hb') hz
    (by rw [hz']; exact hh)),?_,?_⟩
  · rw [hz']
    unfold y Chart.project
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : D.S, (↑(B^(c*r)):ℝ)*B := by
        apply Finset.sum_le_sum
        intro v _
        rw [norm_smul,Real.norm_eq_abs,hcoeff,abs_of_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))]
        exact mul_le_mul ((mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le).trans
          (Nat.cast_le.mpr hq')) (row_norm (D.small _ v.property)) (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((D.card hr).trans hr'))
          (by positivity)).trans ?_
        push_cast
        exact le_of_eq (by ring)
  intro v
  have ht := D.coeff_zero v hh
  rw [map_sub,sub_eq_zero,hcoeff] at ht
  rw [hz',show D.coeff v y = _ from ht.symm,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq.ne')]
  exact ⟨by rw [abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le,
    ⌊t v⌋,rfl⟩

def Tile (S : Scheme C) (ψ : G → ℂ) (i P : ℕ) :=
  ∀ x ∈ S.F.H i, ∃ b ∈ S.periods ψ, b ∈ S.F.H i ∧ ‖C.log (x*b)‖ ≤ (P:ℝ)

theorem tile (hw : S.Weight s c B) (h : S.Observable d c B ψ)
    (hr : Fintype.card I ≤ r) (hr' : r ≤ B) (n : ℕ) (hi : 0 < i) (hi' : s+1 ≤ i+n) :
    S.Tile ψ i (B^tileCost c r n) := by
  have hB := hw.bounds.two
  have hc := hw.bounds.pos
  induction n generalizing i with
  | zero =>
    intro x hx
    have he : x = 1 := Subgroup.mem_bot.mp (hw.stop.le (S.F.down (by omega) hx))
    exact ⟨1,(S.periods ψ).one_mem,(S.F.H _).one_mem,by simp [he,C.one]⟩
  | succ n ih =>
    intro x hx
    obtain ⟨D⟩ := chart hr hB (S.down (Nat.le_succ i)) (hw.short _) (hw.short _)
    obtain ⟨q,hq,hq',hp⟩ := common_period h hr (by omega) hi D
    obtain ⟨b,hb,hb',z,hz,hrz,hz',_⟩ := tile_layer D hr hr' hi hq hq' hp hx
    obtain ⟨u,hu,hu',hsmall⟩ := ih (i := i+1) (by omega) (by omega) _ hrz
    refine ⟨b*u,(S.periods ψ).mul_mem hb hu,(S.F.H _).mul_mem hb'
      (S.F.down (Nat.le_succ _) hu'),?_⟩
    have he : tileCost c r (n+1) = tileCost c r n*c := by rw [tileCost,tileCost,pow_succ,mul_assoc]
    have hl : c*r+2 ≤ tileCost c r n := Nat.le_mul_of_pos_right _ (pow_pos hc _)
    have hm := hw.bounds.product (Nat.le_self_pow (tile_pos hc r n).ne' _) z _
      (hz'.trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) hl))) hsmall
    rw [he,pow_mul]
    simpa only [← mul_assoc,mul_inv_cancel_left,mul_inv_cancel,one_mul] using hm

end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter
