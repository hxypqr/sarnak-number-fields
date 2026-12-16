module

public import SarnakK.DetectKQuotientRows

/-! # Polynomial obstructions and pullback from the first graded quotient -/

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
open Polynomial

structure Horizontal (S : Scheme C) (d : ℕ) (a : I → ℤ) : Prop where
  active : ¬S.V 1 ≤ LinearMap.ker (form a)
  add : S.F.Additive (C.char a)
  kill : S.V (d+1) ≤ LinearMap.ker (form a)

def Witness (S : Scheme C) (d L M : ℕ) (f : ℕ → G) :=
  ∃ a : I → ℤ, Short.size M a ∧ S.Horizontal d a ∧
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ (∀ n : ℕ, C.char a (f n) = p.eval (n:ℝ)) ∧
      ∀ i, 0 < i → Near (p.coeff i) (M/(L:ℝ)^i)

theorem Witness.mono (h : S.Witness d L B f) (hle : B ≤ M) :
    S.Witness d L M f := by
  obtain ⟨a,ha,hw,p,hp,he,hn⟩ := h
  exact ⟨a,fun i => (ha i).trans hle,hw,p,hp,he,fun i hi => (hn i hi).mono (by gcongr)⟩

theorem small_witness {p : Polynomial ℝ} (ha : Short.size B a) (hw : S.Horizontal d a)
    (hp : p.natDegree ≤ d) (he : ∀ n : ℕ, C.char a (f n) = p.eval (n:ℝ))
    (hn : Small L M d 1 p) : S.Witness d L (M*B+M) f := by
  obtain ⟨q,hq,hq',hh⟩ := hn
  let k := fun i => (q:ℤ)*a i
  have hk (x : I → ℝ) : form k x = q * form a x := by
    change (∑ i, (k i:ℝ)*x i) = q * ∑ i, (a i:ℝ)*x i
    simp only [k,Int.cast_mul,Int.cast_natCast,Finset.mul_sum,mul_assoc]
  have hk' (x : G) : C.char k x = q * C.char a x := hk _
  refine ⟨k,?_,⟨?_,?_,?_⟩,Polynomial.C (q:ℝ)*p,?_,?_,?_⟩
  · intro i
    rw [show k i = (q:ℤ)*a i from rfl,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul hq' (ha i)).trans (Nat.le_add_right _ _)
  · intro h
    apply hw.active
    intro v hv
    have ht := LinearMap.mem_ker.mp (h hv)
    rw [hk] at ht
    exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp ht).resolve_left (by positivity))
  · intro x hx y hy
    rw [hk',hk',hk',hw.add.mul hx hy,mul_add]
  · intro v hv
    rw [LinearMap.mem_ker,hk,LinearMap.mem_ker.mp (hw.kill hv),mul_zero]
  · exact (natDegree_C_mul_le _ _).trans hp
  · intro n
    rw [hk',he,eval_mul,eval_C]
  intro i hi
  rw [coeff_C_mul]
  by_cases hi' : i ≤ d
  · exact (hh i hi hi').mono (by gcongr; omega)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),mul_zero]
  exact ⟨0,by simp; positivity⟩

def abscissa (D : Chart (S.V 1) (S.V 2) B H) (q : ℕ) (x : G) (v : D.S) :=
  D.coeff v (C.log x) / q

def translateCost (r B H q P : ℕ) := r*(P*massCost r B H*H) + (massCost r B H*q)*P

theorem line_witness (hr : Fintype.card I ≤ r) (hq : 0 < q) (hd : 0 < d)
    (hf : f ∈ S.F.poly.H 0) (h₀ : f 0 = 1)
    (h : Relation L P (abscissa D q (f 1))) :
    S.Witness d L (translateCost r B H q P) f := by
  obtain ⟨l,hl,hs,z,hz⟩ := h
  let a := D.translate l
  have hw : S.Horizontal d a := by
    refine ⟨D.translate_active hl,?_,(S.down (show 2 ≤ d+1 by omega)).trans (D.translate_zero l)⟩
    intro x hx y hy
    exact S.log_add (S.start hx) (S.start hy) (D.translate_zero l)
  have hlin (n : ℕ) : C.char a (f n) = n*C.char a (f 1) := by
    have hn : form a (C.log (Layers.Box.part f (f 1) n)) = 0 :=
      D.translate_zero l ((S.mem _ _).mp (Layers.first_linear hf h₀ n))
    change C.char a (f n*((f 1)^n)⁻¹) = 0 at hn
    rwa [hw.add.div (Layers.value hf _) ((S.F.H _).pow_mem (Layers.value hf _) n),
      hw.add.pow (Layers.value hf _),sub_eq_zero] at hn
  refine ⟨a,fun i => (D.translate_bound hr hs i).trans (Nat.le_add_right _ _),hw,
    Polynomial.C (C.char a (f 1))*X,?_,?_,?_⟩
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)
  · intro n
    rw [hlin,eval_mul,eval_C,eval_X,mul_comm]
  intro i hi
  rw [coeff_C_mul,coeff_X]
  split
  · rename_i h'
    subst i
    rw [mul_one,pow_one]
    have he : C.char a (f 1) = D.mass * (q:ℝ) * form l (abscissa D q (f 1)) := by
      change form (D.translate l) _ = _ * ∑ v, (l v:ℝ) * abscissa D q (f 1) v
      rw [D.translate_eq,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      unfold abscissa
      field_simp
    refine ⟨D.mass * (q:ℤ) * z,?_⟩
    rw [he,Int.cast_mul,Int.cast_mul,Int.cast_natCast,← mul_sub,abs_mul,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ q)]
    have hm : |(D.mass:ℝ)| ≤ massCost r B H := cast_abs (D.prod_bound hr _)
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hm (by positivity)) hz
      (by positivity) (by positivity)).trans ?_
    rw [← mul_div_assoc,← Nat.cast_mul,← Nat.cast_mul]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left _ _)) (by positivity)
  rw [mul_zero]
  exact ⟨0,by simp; positivity⟩

end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter

end
end

/-! # Separating the diagonal and vertical polynomial contributions -/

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
open Polynomial Layers Layers.Box

def diagRow (w : I ⊕ I → ℤ) (i : I) := w (.inl i)+w (.inr i)

omit [Fintype I] in
theorem diag_size (hw : Short.size P w) : Short.size (2*P) (diagRow w) := by
  intro i
  rw [diagRow]
  exact (Int.natAbs_add_le _ _).trans (by have := hw (.inl i); have := hw (.inr i); omega)

omit [Fintype I] in
theorem vertical_size (hw : Short.size P w) : Short.size P (w ∘ Sum.inl) :=
  fun _ => hw _

theorem diag_kill (hw : S.square.Horizontal d w) :
    S.V (d+1) ≤ LinearMap.ker (form (diagRow w)) := by
  intro v hv
  let x := C.log.symm v
  have hx : x ∈ S.F.H (d+1) := S.exp_mem.mpr hv
  have h : (x,x) ∈ S.square.F.H (d+1) := by
    change (x,x) ∈ S.F.square.H (max (d+1) 1)
    rw [max_eq_left (by omega)]
    exact ⟨hx,hx,by rw [mul_inv_cancel]; exact (S.F.H _).one_mem⟩
  have hh : C.double.char w (x,x) = 0 := hw.kill ((S.square.mem _ _).mp h)
  change Layers.Box.diagonal (C.double.char w) x = 0 at hh
  rw [C.char_diag,Model.char,show C.log x = v from C.log.apply_symm_apply v] at hh
  exact LinearMap.mem_ker.mpr hh

theorem vert_kill (hw : S.square.Horizontal d w) :
    S.V (d+2) ≤ LinearMap.ker (form (w ∘ Sum.inl)) := by
  intro v hv
  let x := C.log.symm v
  have hx : x ∈ S.F.H (d+2) := S.exp_mem.mpr hv
  have h : (x,1) ∈ S.square.F.H (d+1) := by
    change (x,1) ∈ S.F.square.H (max (d+1) 1)
    rw [max_eq_left (by omega)]
    exact ⟨S.F.down (Nat.le_succ _) hx,(S.F.H _).one_mem,by rwa [inv_one,mul_one]⟩
  have hh : C.double.char w (x,1) = 0 := hw.kill ((S.square.mem _ _).mp h)
  change vertical (C.double.char w) x = 0 at hh
  rw [C.char_vert,Model.char,show C.log x = v from C.log.apply_symm_apply v] at hh
  exact LinearMap.mem_ker.mpr hh

theorem vert_active (hw : S.square.Horizontal d w)
    (hd : S.V 1 ≤ LinearMap.ker (form (diagRow w))) :
    ¬S.V 2 ≤ LinearMap.ker (form (w ∘ Sum.inl)) := by
  intro hv
  apply hw.active
  intro u hu
  let x := C.double.log.symm u
  have hx : x ∈ S.square.F.H 1 := S.square.exp_mem.mpr hu
  have hx' : x.1 ∈ S.F.H 1 ∧ x.2 ∈ S.F.H 1 ∧ x.1*x.2⁻¹ ∈ S.F.H 2 := hx
  have hdiag : C.double.char w (x.2,x.2) = 0 := by
    change Layers.Box.diagonal (C.double.char w) x.2 = 0
    rw [C.char_diag]
    exact hd ((S.mem _ _).mp hx'.2.1)
  have hvert : C.double.char w (x.1*x.2⁻¹,1) = 0 := by
    change vertical (C.double.char w) _ = 0
    rw [C.char_vert]
    exact hv ((S.mem _ _).mp hx'.2.2)
  have he : C.double.char w x = 0 := by
    have ha : (x.1*x.2⁻¹,1) ∈ S.square.F.H 1 :=
      ⟨S.start hx'.2.2,(S.F.H 1).one_mem,by simpa using hx'.2.2⟩
    have hb : (x.2,x.2) ∈ S.square.F.H 1 :=
      ⟨hx'.2.1,hx'.2.1,by rw [mul_inv_cancel]; exact (S.F.H 2).one_mem⟩
    have eq : (x.1*x.2⁻¹,1)*(x.2,x.2) = x := by simp
    have hmul := hw.add.mul ha hb
    rwa [eq,hvert,hdiag,zero_add] at hmul
  rw [Model.char,show C.double.log x = u from C.double.log.apply_symm_apply u] at he
  exact LinearMap.mem_ker.mpr he

structure Components (C : Model G I) (d : ℕ) (w : I ⊕ I → ℤ) (f : ℕ → G)
    (p u : Polynomial ℝ) : Prop where
  dp : p.natDegree ≤ d
  du : u.natDegree ≤ d+1
  diag : ∀ n : ℕ, C.char (diagRow w) (f n) = p.eval (n:ℝ)
  vert : ∀ n : ℕ, C.char (w ∘ Sum.inl) (part f (f 1) n) = u.eval (n:ℝ)

theorem components (hf : f ∈ S.F.poly.H 0) (hw : S.square.Horizontal d w) :
    ∃ p u : Polynomial ℝ, Components C d w f p u := by
  obtain ⟨p,hp,hp'⟩ := S.char_poly hf (diag_kill hw)
  obtain ⟨u,hu,hu'⟩ := S.char_poly (part_poly hf (S.start (value hf 1))) (vert_kill hw)
  exact ⟨p,u,hp,hu,hp',hu'⟩

structure Nonlinear (S : Scheme C) (d L M : ℕ) (f : ℕ → G) (a : I → ℤ) : Prop where
  short : Short.size M a
  compatible : S.Compatible a
  active : ¬S.V 2 ≤ LinearMap.ker (form a)
  kill : S.V (d+1) ≤ LinearMap.ker (form a)
  small : ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ (∀ n : ℕ, C.char a (f n) = p.eval (n:ℝ))
    ∧ Small L M d 2 p

def Alternative (S : Scheme C) (d L M : ℕ) (f : ℕ → G) :=
  S.Witness d L M f ∨ ∃ a, S.Nonlinear d L M f a

theorem Alternative.mono (h : S.Alternative d L B f) (hle : B ≤ M) :
    S.Alternative d L M f := by
  rcases h with hw | ⟨a,ha⟩
  · exact Or.inl (hw.mono hle)
  obtain ⟨p,hp,he,hs⟩ := ha.small
  exact Or.inr ⟨a,fun i => (ha.short i).trans hle,ha.compatible,ha.active,ha.kill,
    p,hp,he,hs.mono hle⟩

theorem of_vanishing {p u : Polynomial ℝ}
    (hf : f ∈ S.F.poly.H 0) (hw : S.square.Horizontal d w) (hs : Short.size P w)
    (hh : Components C d w f p u) (hc : S.Compatible (w ∘ Sum.inl))
    (hp : Small L M (d+1) 1 p) (hu : Small L M (d+1) 2 u) :
    S.Alternative (d+1) L (M*(2*P)+M+P) f := by
  by_cases h : S.V 1 ≤ LinearMap.ker (form (diagRow w))
  · let t := C.char (w ∘ Sum.inl) (f 1)
    refine Or.inr ⟨w ∘ Sum.inl,fun i => (hs (.inl i)).trans (Nat.le_add_left _ _),
      hc,vert_active hw h,vert_kill hw,u+Polynomial.C t*X,?_,?_,?_⟩
    · exact natDegree_add_le_of_degree_le hh.du
        ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega))
    · intro n
      have he := hh.vert n
      rw [Layers.Box.part,hc.additive.div (value hf _) ((S.F.H _).pow_mem (value hf _) n),
        hc.additive.pow (value hf _),sub_eq_iff_eq_add] at he
      rw [he,eval_add,eval_mul,eval_C,eval_X,mul_comm t]
    obtain ⟨q,hq,hq',hn⟩ := hu
    refine ⟨q,hq,by omega,?_⟩
    intro i hi hi'
    rw [coeff_add,coeff_C_mul,coeff_X,ite_eq_right (by omega : ¬(1:ℕ) = i),mul_zero,add_zero]
    exact (hn i hi hi').mono (by gcongr; omega)
  exact Or.inl ((small_witness (diag_size hs)
    (show S.Horizontal (d+1) (diagRow w) from
      ⟨h,Scheme.diagonal hw.add,(S.down (Nat.le_succ _)).trans (diag_kill hw)⟩)
    (hh.dp.trans (Nat.le_succ _)) hh.diag hp).mono (Nat.le_add_right _ _))

end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter

end
end

/-! # Selecting one square character and recovering its scalar coefficient identities -/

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

open Layers Layers.Box Polynomial
namespace Scheme

def GoodRow (S : Scheme C) (d L P : ℕ) (f : ℕ → G) (a : I → ℤ) :=
  Short.size P a ∧ S.Horizontal d a ∧ ∃ p : Polynomial ℝ,
    p.natDegree ≤ d ∧ (∀ n : ℕ, C.char a (f n) = p.eval (n:ℝ)) ∧
      ∀ i, 0 < i → Near (p.coeff i) (P/(L:ℝ)^i)

theorem select_character {A : Finset ℕ} {g : ℕ → ℕ → G} (hr : Fintype.card I ≤ r)
    (hL : 0 < L) (hA : L ≤ M*A.card) (h : ∀ m ∈ A, S.Witness d L P (g m)) :
    ∃ w, Short.size P w ∧ S.Horizontal d w ∧ ∃ A' ⊆ A,
      L ≤ M*(2*P+1)^r*A'.card ∧ ∀ m ∈ A', S.GoodRow d L P (g m) w := by
  have hn := Nat.pos_of_mul_pos_left (hL.trans_le hA)
  let R := allRows I P
  have hh : ∀ m ∈ A, ∃ w ∈ R, S.GoodRow d L P (g m) w := by
    intro m hm
    obtain ⟨w,hw,hw'⟩ := h m hm
    exact ⟨w,mem_allRows.mpr hw,hw,hw'⟩
  choose! k hk hk' using hh
  obtain ⟨w,hw,hw'⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hk
    ((Nat.mul_div_le (A.card-1) R.card).trans_lt (by omega : A.card-1 < A.card))
  let A' := A.filter (fun m => k m = w)
  have hp : 0 < R.card := Finset.card_pos.mpr ⟨w,hw⟩
  have hb : A.card ≤ R.card*A'.card := by
    rw [Nat.mul_comm R.card]
    have ht : A.card-1 < A'.card * R.card := (Nat.div_lt_iff_lt_mul hp).mp hw'
    omega
  have hg : ∀ m ∈ A', S.GoodRow d L P (g m) w := by
    intro m hm
    obtain ⟨hm',he⟩ := Finset.mem_filter.mp hm
    rw [← he]
    exact hk' m hm'
  obtain ⟨m,hm⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le hb))
  refine ⟨w,(hg _ hm).1,(hg _ hm).2.1,A',Finset.filter_subset _ _,?_,hg⟩
  rw [mul_assoc]
  exact hA.trans (Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_right _ (allRows_card hr P))))

theorem paired_of_row {A : Finset ℕ} {g b : ℕ → G} {p u : Polynomial ℝ}
    (hf : f ∈ S.F.poly.H 0) (h₀ : f 0 = 1)
    (hg : ∀ m, g m ∈ S.F.H 1) (he : ∀ m, f 1^m*b m = g m)
    (hh : Components C d w f p u)
    (h : ∀ m ∈ A, S.square.GoodRow d L P (orbit f m (g m) (b m)) w) :
    Paired L P A p u (fun m => bracket (C.double.char w) (f 1) (g m)) := by
  intro m hm i hi
  obtain ⟨_,hw,Q,_,hQ,hQ'⟩ := h m hm
  let a := bracket (C.double.char w) (f 1) (g m)
  have ht : Q = p+taylor (m:ℝ) u-u+Polynomial.C a*X := by
    apply PowerPath.on_naturals
    intro n
    have hv (j : ℕ) := S.start (value hf j)
    rw [← hQ,formula hw.add hv (hv 1) (hg m) (first_linear hf h₀) (he m),
      C.char_diag,C.char_vert,eval_add,eval_sub,eval_add,eval_mul,eval_C,eval_X,
      taylor_eval,← Nat.cast_add,← hh.diag,← hh.vert,← hh.vert]
    change _ + (_ - _) + (n:ℝ)*a = _ + _ - _ + a*n
    unfold diagRow
    ring
  have hi' := hQ' i hi
  rw [ht,coeff_add,coeff_sub,coeff_add,coeff_C_mul,coeff_X] at hi'
  rw [cross_eval]
  simpa only [a,mul_ite,mul_one,mul_zero,eq_comm] using hi'

end Scheme

theorem Paired.scale {A : Finset ℕ} {p u : Polynomial ℝ} {σ τ : ℕ → ℝ}
    (h : Paired L P A p u σ) (hτ : ∀ i, τ i = q*σ i) (hM : q*P ≤ M) :
    Paired L M A (Polynomial.C (q:ℝ)*p) (Polynomial.C (q:ℝ)*u) τ := by
  intro m hm i hi
  obtain ⟨z,hz⟩ := h m hm i hi
  have he : (cross (Polynomial.C (q:ℝ)*p) (Polynomial.C (q:ℝ)*u) i).eval (m:ℝ) +
      (if i = 1 then τ m else 0) =
      q*((cross p u i).eval (m:ℝ) + (if i = 1 then σ m else 0)) := by
    rw [cross_eval,cross_eval,taylor_mul,taylor_C,coeff_C_mul,coeff_C_mul,coeff_C_mul,hτ]
    split <;> ring
  refine ⟨(q:ℤ)*z,?_⟩
  rw [he,Int.cast_mul,Int.cast_natCast,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
  rw [← mul_div_assoc,← Nat.cast_mul]
  gcongr

end SarnakK.PrimeTransfer.MarkWave.OneParameter

end
end

/-! # Dichotomy between a horizontal obstruction and a nonlinear rank drop -/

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

open Layers Layers.Box Polynomial
def Managed (D : ℕ → ℕ) :=
  (∀ u : ℕ → ℕ, TowerBound u → TowerBound (fun n => D (u n))) ∧ (∀ r, 0 < D r)

namespace Scheme

def commEntry (C : Model G I) (w : I ⊕ I → ℤ) (u v : I → ℤ) :=
  bracket (C.double.char w) (C.log.symm (Short.row u)) (C.log.symm (Short.row v))

structure Matrix (D : Chart (S.V 1) (S.V 2) B H) (w : I ⊕ I → ℤ)
    (q b : ℕ) (κ : D.S → D.S → ℤ) : Prop where
  loc : ∀ x, LocallyBounded C (bracket (C.double.char w) x)
  entry : ∀ v u : D.S, (κ v u:ℝ) = b * (q:ℝ)^2 * commEntry C w u.val v.val

variable {b : ℕ} {κ : D.S → D.S → ℤ}

theorem Matrix.formula (hm : Matrix D w q b κ) (hq : 0 < q)
    (hw : S.square.Horizontal d w)
    (hx : x ∈ S.F.H 1) (hy : y ∈ S.F.H 1) :
    dot (fun v => form (κ v) (abscissa D q x)) (abscissa D q y) =
      b*bracket (C.double.char w) x y := by
  rw [bracket_formula D hw.add hm.loc hx hy,Finset.mul_sum,dot]
  apply Finset.sum_congr rfl
  intro v _
  change (∑ u, (κ v u:ℝ)*abscissa D q x u)*_ = _
  rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [hm.entry]
  unfold abscissa commEntry
  field_simp

theorem Matrix.vanish (hm : Matrix D w q b κ) (hq : 0 < q) (hb : 0 < b)
    (hw : S.square.Horizontal d w) (hz : ∀ v, κ v = 0) :
    ∀ x ∈ S.F.H 1, ∀ y ∈ S.F.H 1, bracket (C.double.char w) x y = 0 := by
  intro x hx y hy
  have hh := hm.formula hq hw hx hy
  have ht (v : D.S) : form (κ v) (abscissa D q x) = 0 := by
    change (∑ u, (κ v u:ℝ)*_) = 0
    simp [hz]
  simp only [dot,ht,zero_mul,Finset.sum_const_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (by positivity)

theorem pull_bound {j : ℕ} (hm : 2 ≤ M) (hr : r ≤ M) (hb : B ≤ M)
    (hh : H ≤ M) (hq : q ≤ M) :
    translateCost r B H q (M^j) ≤ M^(j+4*r+3) := by
  have ht : r*(H*B)+1 ≤ M^4 := by
    have hu : r*(H*B) ≤ M^3 := (Nat.mul_le_mul hr (Nat.mul_le_mul hh hb)).trans (by ring_nf; exact le_rfl)
    have h₁ : M^3+M^3 ≤ M^4 := by rw [← Nat.mul_two,pow_succ M 3]; gcongr
    exact (Nat.add_le_add hu (one_le_pow₀ (by omega))).trans h₁
  have hd : massCost r B H ≤ M^(4*r) := by
    rw [massCost,pow_mul]
    exact Nat.pow_le_pow_left ht _
  have hp : M ≤ M*M := Nat.le_mul_of_pos_right _ (by omega)
  have h₁ : r*(M^j*massCost r B H*H) ≤ M^(j+4*r+2) := by
    refine (Nat.mul_le_mul hr (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hh)).trans ?_
    rw [pow_add,pow_add]
    exact le_of_eq (by ring)
  have h₂ : massCost r B H*q*M^j ≤ M^(j+4*r+2) := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd (hq.trans hp))).trans ?_
    rw [pow_add,pow_add]
    exact le_of_eq (by ring)
  exact (Nat.add_le_add h₁ h₂).trans (by rw [← Nat.mul_two,pow_succ M (j+4*r+2)]; gcongr)

set_option maxHeartbeats 600000 in
theorem pair_step (d : ℕ) :
    ∃ E : ℕ → ℕ, Managed E ∧ ∀ r M L : ℕ, 11 ≤ M → r+1 ≤ M → M^E r ≤ L →
      ∀ {G I : Type} [Group G] [Fintype I] {C : Model G I} (S : Scheme C),
      Fintype.card I ≤ r → ∀ B H q b P : ℕ, B ≤ M → H ≤ M → 0 < q → q ≤ M →
      0 < b → P ≤ M → b*P ≤ M →
      ∀ D : Chart (S.V 1) (S.V 2) B H, ∀ f : ℕ → G, f ∈ S.F.poly.H 0 → f 0 = 1 →
      ∀ g z : ℕ → G, (∀ m, g m ∈ S.F.H 1) → (∀ m, f 1^m*z m = g m) →
      Lift M (abscissa D q (f 1)) (abscissa D q ∘ g) →
      ∀ A ⊆ Finset.range L, L ≤ M*A.card →
      ∀ w : I ⊕ I → ℤ, Short.size P w → S.square.Horizontal d w →
      (∀ m ∈ A, S.square.GoodRow d L P (orbit f m (g m) (z m)) w) →
      ∀ κ : D.S → D.S → ℤ, Matrix D w q b κ → (∀ v, Short.size M (κ v)) →
      (∀ v, |form (κ v) (abscissa D q (f 1))| ≤ M) → S.Alternative (d+1) L (M^E r) f := by
  obtain ⟨D,hD,hd,h₁⟩ := paired_nonzero (d+1)
  obtain ⟨j,hj,h₂⟩ := paired_zero (d+1)
  let E := fun r => D r+4*r+3+(j+3)
  refine ⟨E,⟨?_,fun r => by unfold E; omega⟩,?_⟩
  · intro u hu
    exact (((hD u hu).add ((TowerBound.const 4).mul hu)).add
      (TowerBound.const 3)).add (TowerBound.const _)
  intro r M L hm hr hl G I _ _ C S hi B H q b P hB hH hq hq' hb hp hp' D' f hf h₀
    g z hg he hx A ha ha' w hs hw hw' κ hk hk' hk''
  obtain ⟨p,u,hh⟩ := components hf hw
  have hu := paired_of_row hf h₀ hg he hh hw'
  have hv := S.start (value hf 1)
  have ht : 0 < M := by omega
  have hr' := D'.card hi
  by_cases hn : ∃ v, κ v ≠ 0
  · have hc := hu.scale (τ := fun m => dot (fun v => form (κ v) (abscissa D' q (f 1)))
        ((abscissa D' q ∘ g) m)) (fun m => hk.formula hq hw hv (hg m)) hp'
    have hh' := h₁ r M L hm ((Nat.pow_le_pow_right ht (by unfold E; omega : D r ≤ E r)).trans hl)
      A ha ha' _ _ ((natDegree_C_mul_le _ _).trans hh.du) κ _ _ hr' (by omega) hk' hn hk'' hx hc
    have h := line_witness hi hq (Nat.succ_pos d) hf h₀ hh'
    exact Or.inl (h.mono ((pull_bound (by omega : 2 ≤ M) (by omega : r ≤ M) hB hH hq').trans
      (Nat.pow_le_pow_right ht (Nat.le_add_right _ _))))
  push Not at hn
  have hz := hk.vanish hq hb hw hn
  have heq : (fun m => bracket (C.double.char w) (f 1) (g m)) = 0 :=
    funext fun m => hz _ hv _ (hg m)
  rw [heq] at hu
  obtain ⟨h₃,h₄⟩ := h₂ M L (by omega)
    ((Nat.pow_le_pow_right ht (by unfold E; omega : j ≤ E r)).trans hl) A ha ha' p u hh.du
    (fun m hm' i hi' => (hu m hm' i hi').mono (by gcongr))
  apply (of_vanishing hf hw hs hh (compatible hw.add hz) h₃ h₄).mono
  have hle : M ≤ M^j := Nat.le_self_pow hj.ne' _
  refine le_trans ?_ (Nat.pow_le_pow_right ht (by unfold E; omega : j+3 ≤ E r))
  have hh' : M^j*(2*P)+M^j+P ≤ M^j*(4*M) := by
    have h₅ := Nat.mul_le_mul_left (M^j) hp
    have h₆ := Nat.le_mul_of_pos_right (M^j) ht
    nlinarith
  rw [pow_add]
  exact hh'.trans (Nat.mul_le_mul_left _ (by rw [pow_succ M 2]; gcongr; nlinarith))

end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter

end
end

/-! # Quantitative operation bounds and their stability under doubling -/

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
namespace Model

structure Bounds (C : Model G I) (c B : ℕ) : Prop where
  two : 2 ≤ B
  pos : 0 < c
  product : ∀ {P : ℕ}, B ≤ P → ∀ x y, ‖C.log x‖ ≤ (P:ℝ) → ‖C.log y‖ ≤ (P:ℝ) →
    ‖C.log (x*y)‖ ≤ ((P^c:ℕ):ℝ)
  conjugate : ∀ {P : ℕ}, B ≤ P → ∀ x y, ‖C.log x‖ ≤ (P:ℝ) → ‖C.log y‖ ≤ 1 →
    ‖C.log (x*y*x⁻¹)‖ ≤ ((P^c:ℕ):ℝ)*‖C.log y‖
  rational : ∀ {P : ℕ}, B ≤ P → ∀ v w : I → ℤ, Short.size P v → Short.size P w →
    ShortVector (P^c) (C.log ⁅C.log.symm (Short.row v),C.log.symm (Short.row w)⁆)

theorem Bounds.mono (h : C.Bounds c B) (hp : B ≤ P) (hc : c ≤ d) : C.Bounds d P := by
  refine ⟨h.two.trans hp,h.pos.trans_le hc,?_,?_,?_⟩
  · intro N hn x y hx hy
    exact (h.product (hp.trans hn) x y hx hy).trans
      (Nat.cast_le.mpr (Nat.pow_le_pow_right (by have := h.two; omega) hc))
  · intro N hn x y hx hy
    exact (h.conjugate (hp.trans hn) x y hx hy).trans
      (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.pow_le_pow_right (by have := h.two; omega) hc)) (norm_nonneg _))
  intro N hn v w hv hw
  exact (h.rational (hp.trans hn) _ _ hv hw).mono
    (Nat.pow_le_pow_right (by have := h.two; omega) hc)

theorem norm_sum (u : I ⊕ I → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ‖u‖ ≤ R ↔ ‖u ∘ Sum.inl‖ ≤ R ∧ ‖u ∘ Sum.inr‖ ≤ R := by
  simp only [pi_norm_le_iff_of_nonneg hR,Function.comp_apply]
  exact ⟨fun h => ⟨fun i => h _,fun i => h _⟩,fun h i => Sum.rec h.1 h.2 i⟩

theorem norm_double (C : Model G I) (x : G × G) {R : ℝ} (hR : 0 ≤ R) :
    ‖C.double.log x‖ ≤ R ↔ ‖C.log x.1‖ ≤ R ∧ ‖C.log x.2‖ ≤ R :=
  norm_sum _ R hR

theorem short_double {v : I ⊕ I → ℝ} (hb : 0 < B)
    (hv : ShortVector B (v ∘ Sum.inl)) (hw : ShortVector B (v ∘ Sum.inr)) :
    ShortVector (B^2) v := by
  obtain ⟨q,hq,hq',hq''⟩ := hv.rational
  obtain ⟨m,hm,hm',hm''⟩ := hw.rational
  rw [pow_two]
  refine ⟨((norm_sum _ _ (Nat.cast_nonneg B)).mpr ⟨hv.norm_le,hw.norm_le⟩).trans
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hb)),
    q*m,Nat.mul_pos hq hm,Nat.mul_le_mul hq' hm',?_⟩
  rintro (i|i)
  · exact (hq'' i).enlarge (dvd_mul_right q m)
  exact (hm'' i).enlarge (dvd_mul_left m q)

theorem Bounds.double (h : C.Bounds c B) : C.double.Bounds (c*2) B := by
  have h' := h.mono le_rfl (Nat.le_mul_of_pos_right c (by decide : 0 < 2))
  refine ⟨h.two,h'.pos,?_,?_,?_⟩
  · intro P hp x y hx hy
    obtain ⟨hx₁,hx₂⟩ := (C.norm_double _ (by positivity)).mp hx
    obtain ⟨hy₁,hy₂⟩ := (C.norm_double _ (by positivity)).mp hy
    exact (C.norm_double _ (by positivity)).mpr
      ⟨h'.product hp _ _ hx₁ hy₁,h'.product hp _ _ hx₂ hy₂⟩
  · intro P hp x y hx hy
    obtain ⟨hx₁,hx₂⟩ := (C.norm_double _ (by positivity)).mp hx
    obtain ⟨hy₁,hy₂⟩ := (C.norm_double y (norm_nonneg _)).mp le_rfl
    exact (C.norm_double _ (by positivity)).mpr
      ⟨(h'.conjugate hp _ _ hx₁ (hy₁.trans hy)).trans
        (mul_le_mul_of_nonneg_left hy₁ (by positivity)),
       (h'.conjugate hp _ _ hx₂ (hy₂.trans hy)).trans
        (mul_le_mul_of_nonneg_left hy₂ (by positivity))⟩
  intro P hp v w hv hw
  rw [pow_mul]
  refine short_double (pow_pos (by have := h.two; omega) _) ?_ ?_
  · exact h.rational hp (v ∘ Sum.inl) (w ∘ Sum.inl) (fun i => hv _) (fun i => hw _)
  exact h.rational hp (v ∘ Sum.inr) (w ∘ Sum.inr) (fun i => hv _) (fun i => hw _)

theorem Bounds.comm_bound (h : C.Bounds c B) {P : ℕ} (hp : B ≤ P)
    (hx : ‖C.log x‖ ≤ (P:ℝ)) (hy : ‖C.log y‖ ≤ (P:ℝ)) :
    ‖C.log ⁅x,y⁆‖ ≤ (((P^c)^c:ℕ):ℝ) := by
  rw [commutatorElement_def,mul_assoc (x*y)]
  apply h.product (hp.trans (Nat.le_self_pow h.pos.ne' _)) _ _ (h.product hp _ _ hx hy)
  exact h.product hp _ _ (by rwa [C.log_inv,norm_neg]) (by rwa [C.log_inv,norm_neg])

end Model

end SarnakK.PrimeTransfer.MarkWave.OneParameter
