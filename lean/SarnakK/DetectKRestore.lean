module

public import SarnakK.DetectKCorrection
public import SarnakK.DetectKOrigin

/-! # Pulling horizontal obstructions back through a nonlinear correction -/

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

open Polynomial
namespace Scheme
variable {D N t m j : ℕ}

def pullCost (d : ℕ) := originCost d + d + 6

private theorem pull_price (hM : 2 ≤ M) (d : ℕ) :
    M*M*M^d ≤ M^pullCost d ∧
    M*M*(originCost d*M^(d+1)) + M^3*M^d*M ≤ M^pullCost d := by
  have hp : 0 < M := by omega
  have he : originCost d ≤ M^originCost d := exp_dom hM _
  constructor
  · rw [← pow_two,← pow_add]
    exact Nat.pow_le_pow_right hp (by unfold pullCost; omega)
  have h₁ : M*M*(originCost d*M^(d+1)) ≤ M^(originCost d+d+5) := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)).trans ?_
    rw [← pow_two,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right hp (by omega)
  have h₂ : M^3*M^d*M ≤ M^(originCost d+d+5) := by
    rw [← pow_add,← pow_succ]
    exact Nat.pow_le_pow_right hp (by omega)
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← Nat.mul_two,pullCost,pow_succ M (originCost d+d+5)]
  gcongr

private theorem pull_scalar {x y : ℝ} {v : ℤ} (hM : 2 ≤ M)
    (hq : q ≤ M) (hm : 0 < m) (hm' : m ≤ M) (hd : D ≤ M) (hv : v.natAbs ≤ M^3)
    (hx : Near ((D:ℝ)^d*x) ((originCost d*M^(d+1):ℕ)/(L:ℝ)^j))
    (hy : Near (q*y) (M/(L:ℝ)^j)) :
    Near (((q*m*D^d:ℕ):ℝ)*(x+((v:ℝ)/m)*y)) ((M^pullCost d:ℕ)/(L:ℝ)^j) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨k,hk⟩ := hy
  refine ⟨(q:ℤ)*m*i+v*D^d*k,?_⟩
  have he : ((q*m*D^d:ℕ):ℝ)*(x+((v:ℝ)/m)*y) - (((q:ℤ)*m*i+v*D^d*k:ℤ):ℝ) =
      q*(m:ℝ)*((D:ℝ)^d*x-i) + v*(D:ℝ)^d*(q*y-k) := by
    push_cast
    field_simp
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (v*(D:ℝ)^d),abs_mul (v:ℝ),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ q*m),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ D^d)]
  have ha : (q:ℝ)*m ≤ ((M*M:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul hq hm'
  have hb : |(v:ℝ)| * (D:ℝ)^d ≤ ((M^3*M^d:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_pow M d]
    exact mul_le_mul (cast_abs hv) (by gcongr) (by positivity) (by positivity)
  refine (add_le_add (mul_le_mul ha hi (by positivity) (by positivity))
    (mul_le_mul hb hk (by positivity) (by positivity))).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (pull_price hM _).2) (by positivity)

namespace Correction
variable (A : S.Correction d L B f a)

theorem horizontal {k : I → ℤ} (hk : A.axis.compatible.cut.Horizontal d k) :
    S.Horizontal d k := by
  refine ⟨hk.active,?_,?_⟩
  · intro x hx y hy
    exact hk.add x ⟨hx,by omega⟩ y ⟨hy,by omega⟩
  intro v hv
  apply hk.kill
  change v ∈ (if 2 ≤ d+1 then S.V (d+1) ⊓ LinearMap.ker (form a) else S.V (d+1))
  split
  · exact ⟨hv,A.axis.kill hv⟩
  exact hv

set_option maxHeartbeats 600000 in
theorem restore (hf : f ∈ S.F.poly.H 0) (hM : 2 ≤ M) (hr : Fintype.card I ≤ M)
    (hB : B ≤ M) (hm : A.m ≤ M) (hd : 0 < D) (hd' : D ≤ M)
    (ht : t < L) (hn : 0 < N) (hl : L ≤ M*N)
    (hw : A.axis.compatible.cut.Witness d N M (A.restrict D t)) :
    S.Witness d L (M^(pullCost d+2)) f := by
  obtain ⟨k,hk,hw,Q,hQ,hQ',hQ''⟩ := hw
  have hh := A.horizontal hw
  obtain ⟨P,hP,hP'⟩ := S.char_poly (A.poly hf) hh.kill
  have he (n : ℕ) :
      Q.eval (n:ℝ) = P.eval ((t+D*n:ℕ):ℝ)+C.char k (A.right t) := by
    rw [← hQ',restrict,hh.add.mul (Layers.value (A.poly hf) _) (A.right_mem _),hP']
  have h₁ := restore_origin hP hQ hd hd' ht hn hl he hQ''
  have hv : (pairing k A.v).natAbs ≤ M^3 :=
    (pairing_bound hr hk (show Short.size M A.v from fun i => (A.short i).trans hB)).trans
      (le_of_eq (by ring))
  let y := (pairing k A.v:ℝ)/A.m
  let R := P + Polynomial.C y * higher A.p
  have hR : R.natDegree ≤ d := natDegree_add_le_of_degree_le hP
    ((natDegree_C_mul_le _ _).trans ((higher_degree A.high A.degree).trans A.low))
  have hR' (n : ℕ) : C.char k (f n) = R.eval (n:ℝ) := by
    unfold R y
    rw [eval_add,eval_mul,eval_C,← hP',A.formula hf hh.add,sub_add_cancel]
  have hs : Small L (M^pullCost d) d 1 R := by
    refine ⟨A.q*A.m*D^d,Nat.mul_pos (Nat.mul_pos A.qpos A.pos) (pow_pos hd _),?_,?_⟩
    · exact (Nat.mul_le_mul (Nat.mul_le_mul (A.qle.trans hB) hm)
        (Nat.pow_le_pow_left hd' _)).trans (pull_price hM d).1
    intro j hj hj'
    unfold R y
    rw [coeff_add,coeff_C_mul]
    exact pull_scalar hM (A.qle.trans hB) A.pos hm hd' hv (h₁ j hj hj')
      ((A.near j).mono (by gcongr))
  apply (small_witness hk hh hR hR' hs).mono
  have ht : M^pullCost d ≤ M^pullCost d*M := Nat.le_mul_of_pos_right _ (by omega)
  exact (Nat.add_le_add_left ht _).trans
    (by rw [← Nat.mul_two,pow_succ M (pullCost d+1),pow_succ M (pullCost d)]; gcongr)

end Correction
end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter
