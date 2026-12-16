module

public import SarnakK.DetectKTiling

/-! # Simultaneous denominator lifts and normalization of a polynomial orbit -/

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
open Layers Polynomial
variable {ψ : G → ℂ} {g : ℕ → G}

theorem lift_powers (D : Chart (S.V 1) (S.V 2) B H)
    (hw : S.Weight s c B) (h : S.Observable d c B ψ)
    (hr : Fintype.card I ≤ r) (hr' : r ≤ B) (hx : x ∈ S.F.H 1) :
    ∃ q : ℕ, 0 < q ∧ q ≤ B^(c*r) ∧ ∃ g b : ℕ → G,
      (∀ m, b m ∈ S.periods ψ) ∧ (∀ m, x^m*b m = g m) ∧
      (∀ m, g m ∈ S.F.H 1) ∧ (∀ m, ‖C.log (g m)‖ ≤ (↑(B^tileCost c r (s+1)):ℝ)) ∧
      Lift 1 (abscissa D q x) (abscissa D q ∘ g) := by
  have hB := hw.bounds.two
  have hc := hw.bounds.pos
  obtain ⟨q,hq,hq',hp⟩ := common_period h hr (by omega) le_rfl D
  have aux (m : ℕ) :
      ∃ b ∈ S.periods ψ, ‖C.log (x^m*b)‖ ≤ (↑(B^tileCost c r (s+1)):ℝ) ∧
      ∀ v, |abscissa D q (x^m*b) v| ≤ 1 ∧
        ∃ n : ℤ, abscissa D q (x^m*b) v = m*abscissa D q x v - n := by
    obtain ⟨b,hb,_,z,hz,hrz,hz',he⟩ := tile_layer D hr hr' one_pos hq hq' hp ((S.F.H _).pow_mem hx m)
    obtain ⟨u,hu,hu',hsmall⟩ := tile hw h hr hr' s (by decide : 0 < 2) (by omega) _ hrz
    let y := z⁻¹*(x^m*b)*u
    have hy : y ∈ S.F.H 2 := (S.F.H _).mul_mem hrz hu'
    have eq : x^m*(b*u) = z*y := by unfold y; group
    refine ⟨b*u,(S.periods ψ).mul_mem hb hu,?_,?_⟩
    · have he : tileCost c r (s+1) = tileCost c r s*c := by rw [tileCost,tileCost,pow_succ,mul_assoc]
      have hl : c*r+2 ≤ tileCost c r s := Nat.le_mul_of_pos_right _ (pow_pos hc _)
      rw [eq,he,pow_mul]
      exact hw.bounds.product (Nat.le_self_pow (tile_pos hc r s).ne' _) z y
        (hz'.trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) hl))) hsmall
    intro v
    simp only [abscissa,eq,coeff_mul D v one_pos hz (S.start hy),D.coeff_zero v ((S.mem _ _).mp hy),
      add_zero]
    obtain ⟨ht,n,hn⟩ := he v
    refine ⟨ht,n,?_⟩
    rw [hn,C.log_pow,map_smul,smul_eq_mul,mul_div_assoc]
  choose b hb hs he using aux
  exact ⟨q,hq,hq',fun m => x^m*b m,b,hb,fun _ => rfl,
    fun m => (S.F.H _).mul_mem ((S.F.H _).pow_mem hx m) (hb m).1,hs,
    fun m v => by simpa using he m v⟩

theorem Witness.restore {a b z : G}
    (hx : a ∈ S.F.H 1) (hb : b ∈ S.F.H 1) (hz : z ∈ S.periods ψ)
    (hf : f ∈ S.F.poly.H 0) (hd : 0 < d)
    (hw : S.Witness d L M (fun n => a⁻¹*f n*b*z^n)) : S.Witness d L M f := by
  obtain ⟨k,hk,hh,p,hp,he,hn⟩ := hw
  obtain ⟨t,ht⟩ := hz.2.2 _ hh.add
  let u := C.char k a - C.char k b
  refine ⟨k,hk,hh,p+Polynomial.C u-Polynomial.C (t:ℝ)*X,?_,?_,?_⟩
  · exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_add_le_of_degree_le hp (by simp))
      ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)))
  · intro n
    have hs := he n
    have hi := (S.F.H _).inv_mem hx
    have hy := S.start (value hf n)
    have hy' := (S.F.H _).mul_mem hi hy
    have hy'' := (S.F.H _).mul_mem hy' hb
    rw [hh.add.mul hy'' ((S.F.H 1).pow_mem hz.1 n),hh.add.mul hy' hb,hh.add.mul hi hy,
      hh.add.inv hx,hh.add.pow hz.1,ht] at hs
    rw [eval_sub,eval_add,eval_mul,eval_X,eval_C,eval_C,← hs]
    unfold u
    ring
  intro i hi
  rw [coeff_sub,coeff_add,coeff_C_mul,coeff_X,coeff_C,ite_eq_right hi.ne',add_zero]
  obtain ⟨n,hn'⟩ := hn i hi
  split
  · exact ⟨n-t,by rw [Int.cast_sub,mul_one,sub_sub_sub_cancel_right]; exact hn'⟩
  exact ⟨n,by rwa [mul_zero,sub_zero]⟩

def startCost (s c r : ℕ) := tileCost c r s*(c+1)

theorem start_tower (s c : ℕ) {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun i => startCost s c (u i)) :=
  (tile_tower c s hu).mul (TowerBound.const _)

theorem normalize (hw : S.Weight s c B) (h : S.Observable d c B ψ)
    (hr : Fintype.card I ≤ r) (hr' : r ≤ B) (hd : 0 < d) (hf : f ∈ S.F.poly.H 0) :
    ∃ (g : ℕ → G) (χ : G → ℂ), g ∈ S.F.poly.H 0 ∧ g 0 = 1 ∧
      ‖C.log (g 1)‖ ≤ ((B^startCost s c r:ℕ):ℝ) ∧
      S.Observable d c (B^startCost s c r) χ ∧ ψ ∘ f = χ ∘ g ∧
      ∀ L M, S.Witness d L M g → S.Witness d L M f := by
  let T := B^tileCost c r s
  have hB := hw.bounds.two
  have hc := hw.bounds.pos
  have ht : B ≤ T := Nat.le_self_pow (tile_pos hc r s).ne' _
  have ht' : T ≤ B^startCost s c r := by
    rw [startCost,pow_mul]
    exact Nat.le_self_pow (by omega) _
  have hp := tile hw h hr hr' s (by decide : 0 < 1) (by omega)
  obtain ⟨b,hb,hb',hb''⟩ := hp _ (S.start (value hf 0))
  let a := f 0*b
  have ha : a ∈ S.F.H 1 := (S.F.H _).mul_mem (S.start (value hf _)) hb'
  have hi := (S.F.H _).inv_mem ha
  have hv (n : ℕ) := S.start (value hf n)
  obtain ⟨z,hz,hz',hz''⟩ := hp _ ((S.F.H _).mul_mem ((S.F.H _).mul_mem hi (hv 1)) hb')
  let g := fun n : ℕ => a⁻¹*f n*b*z^n
  have hg : g ∈ S.F.poly.H 0 :=
    (S.F.poly.H _).mul_mem ((S.F.poly.H _).mul_mem
      ((S.F.poly.H _).mul_mem (Layers.const (S.F.start hi)) hf)
        (Layers.const (S.F.start hb'))) (Layers.linear hz')
  refine ⟨g,translate a ψ,hg,?_,?_,?_,?_,fun _ _ => Witness.restore ha hb' hz hf hd⟩
  · simp [g,a,mul_assoc]
  · rw [show g 1 = a⁻¹*f 1*b*z by simp [g]]
    exact hz''.trans (Nat.cast_le.mpr ht')
  · rw [startCost,pow_mul]
    exact (h.mono ht le_rfl (by omega)).shift (hw.bounds.mono ht le_rfl) ha hb''
  funext n
  simp only [Function.comp_apply,translate,g,← mul_assoc,mul_inv_cancel,one_mul]
  rw [((S.periods ψ).pow_mem hz n).2.1 _ ((S.F.H _).mul_mem (hv n) hb'),hb.2.1 _ (hv n)]

end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter
