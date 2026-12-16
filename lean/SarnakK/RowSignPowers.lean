module

public import SarnakK.SignBridgeHorizontalDescent

/-!
# Symmetric powers in the integral monomial basis
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

/-- Multi-indices of exactly one degree. -/
abbrev Powers (σ : Type) (d : ℕ) := {m : σ →₀ ℕ // m.degree = d}

instance powersFintype (σ : Type) [Finite σ] (d : ℕ) : Fintype (Powers σ d) :=
  (Finsupp.finite_of_degree_eq d).fintype

variable {σ τ υ R S : Type} [CommRing R] [CommRing S] {d : ℕ}
    [Fintype σ] [Fintype τ] [Fintype υ]

def linVars (A : Matrix σ τ R) (i : σ) : MvPolynomial τ R :=
  ∑ j, X j * C (A i j)

def subst (A : Matrix σ τ R) : MvPolynomial σ R →ₐ[R] MvPolynomial τ R :=
  bind₁ (linVars A)

omit [Fintype σ] in
theorem subst_homogeneous (A : Matrix σ τ R) {p : MvPolynomial σ R} (h : p.IsHomogeneous d) :
    (subst A p).IsHomogeneous d := by
  have hx (i : σ) : (linVars A i).IsHomogeneous 1 := by
    refine IsHomogeneous.sum _ _ _ (fun j _ => ?_)
    rw [mul_comm]
    exact isHomogeneous_C_mul_X _ _
  have hh := h.aeval (linVars A) hx
  rw [one_mul] at hh
  exact hh

omit [Fintype σ] in
theorem subst_mul (A : Matrix σ τ R) (B : Matrix τ υ R) (p : MvPolynomial σ R) :
    subst (A * B) p = subst B (subst A p) := by
  unfold subst
  rw [bind₁_bind₁]
  suffices h : linVars (A * B) = fun i => bind₁ (linVars B) (linVars A i) by rw [h]
  funext i
  simp only [linVars,Matrix.mul_apply,map_sum,map_mul,Finset.mul_sum,
    bind₁_X_right,bind₁_C_right,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem subst_one [DecidableEq σ] (p : MvPolynomial σ R) :
    subst (1 : Matrix σ σ R) p = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact bind₁_C_right _ _
  | add p q hp hq => rw [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,hp,subst,bind₁_X_right]
    simp [linVars,Matrix.one_apply]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 500000 in
omit [Fintype σ] in
theorem subst_map (f : R →+* S) (A : Matrix σ τ R) (p : MvPolynomial σ R) :
    MvPolynomial.map f (subst A p) = subst (A.map f) (MvPolynomial.map f p) := by
  rw [subst,subst,map_bind₁]
  suffices h : (fun i => MvPolynomial.map f (linVars A i)) = linVars (A.map f) by rw [h]
  funext i
  rw [linVars,linVars,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,map_X,map_C,Matrix.map_apply]

/-- The column of coefficients of total degree d. -/
def block (d : ℕ) (p : MvPolynomial σ R) (i : Powers σ d) : R := p.coeff i.val

def assemble (v : Powers σ d → R) : MvPolynomial σ R :=
  ∑ j : Powers σ d, monomial j.val (v j)

theorem assemble_homogeneous (v : Powers σ d → R) :
    (assemble v).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ (fun j _ => isHomogeneous_monomial _ j.property)

theorem block_assemble (v : Powers σ d → R) : block d (assemble v) = v := by
  funext i
  simp only [block,assemble,coeff_sum,coeff_monomial,Subtype.val_inj,Finset.sum_ite_eq']
  simp

theorem assemble_block (d : ℕ) (p : MvPolynomial σ R) :
    assemble (block d p) = homogeneousComponent d p := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_homogeneousComponent]
  by_cases h : m.degree = d
  · rw [ite_eq_left h]
    exact congrFun (block_assemble (block d p)) ⟨m,h⟩
  rw [ite_eq_right h]
  exact (assemble_homogeneous _).coeff_eq_zero h

/-- The pullback matrix on homogeneous coefficients. -/
def symPower (d : ℕ) (A : Matrix σ τ R) : Matrix (Powers τ d) (Powers σ d) R :=
  Matrix.of fun i j => (subst A (monomial j.val 1)).coeff i.val

theorem block_subst_assemble (d : ℕ) (A : Matrix σ τ R) (v : Powers σ d → R) :
    block d (subst A (assemble v)) = symPower d A *ᵥ v := by
  funext i
  simp only [block,assemble,subst,map_sum,coeff_sum,symPower,mulVec,dotProduct,
    of_apply,bind₁_monomial,map_one,one_mul,coeff_C_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem block_subst (d : ℕ) (A : Matrix σ τ R) (p : MvPolynomial σ R) :
    block d (subst A p) = symPower d A *ᵥ block d p := by
  rw [← block_subst_assemble,assemble_block]
  conv_lhs => rw [← sum_homogeneousComponent p,map_sum]
  funext i
  rw [block,coeff_sum]
  rw [Finset.sum_eq_single d]
  · rfl
  · intro m _ hm
    exact (subst_homogeneous A (homogeneousComponent_isHomogeneous _ _)).coeff_eq_zero
      (by rw [i.property]; exact Ne.symm hm)
  intro hd
  have hlt : p.totalDegree < d := by rw [Finset.mem_range] at hd; omega
  simp [homogeneousComponent_eq_zero d p hlt]

omit [Fintype σ] in
theorem symPower_mul (d : ℕ) (A : Matrix σ τ R) (B : Matrix τ υ R) :
    symPower d (A * B) = symPower d B * symPower d A := by
  ext i j
  change (subst (A * B) (monomial j.val 1)).coeff i.val = _
  rw [subst_mul]
  exact congrFun (block_subst d B (subst A (monomial j.val 1))) i

theorem symPower_one [DecidableEq σ] (d : ℕ) :
    symPower d (1 : Matrix σ σ R) = 1 := by
  ext i j
  simp [symPower,subst_one,coeff_monomial,Matrix.one_apply,Subtype.val_inj,eq_comm]

omit [Fintype σ] in
theorem symPower_map (d : ℕ) (f : R →+* S) (A : Matrix σ τ R) :
    (symPower d A).map f = symPower d (A.map f) := by
  ext i j
  simp only [Matrix.map_apply,symPower,of_apply,← coeff_map,subst_map,map_monomial,map_one]


def weight (v : σ → R) (m : Powers σ d) : R := m.val.prod fun i k => (v i)^k

theorem linVars_diagonal [DecidableEq σ] (v : σ → R) (i : σ) :
    linVars (Matrix.diagonal v) i = X i * C (v i) := by
  rw [linVars,Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro j _ hj
    rw [Matrix.diagonal_apply,ite_eq_right (Ne.symm hj),map_zero,mul_zero]
  simp

theorem symPower_diagonal [DecidableEq σ] (d : ℕ) (v : σ → R) :
    symPower d (Matrix.diagonal v) = Matrix.diagonal (weight (d := d) v) := by
  have he (m : Powers σ d) :
      subst (Matrix.diagonal v) (monomial m.val 1) = monomial m.val (weight v m) := by
    rw [subst,bind₁_monomial,monomial_eq]
    simp only [linVars_diagonal,weight,Finsupp.prod,mul_pow,Finset.prod_mul_distrib,
      map_one,one_mul,map_prod,map_pow]
    rw [mul_comm]
  ext i j
  simp only [symPower,of_apply,he,coeff_monomial,Subtype.val_inj,Matrix.diagonal_apply]
  by_cases h : i = j
  · subst i
    simp
  simp [h,Ne.symm h]

theorem weight_factor (m : Powers σ d) :
    ∃ z : Fin d → σ, ∀ v : σ → R, weight v m = ∏ j, v (z j) := by
  have hc : Fintype.card (Σ i, Fin (m.val i)) = d := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,← Finsupp.degree_eq_sum,m.property]
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨fun j => (e.symm j).1,fun v => ?_⟩
  have he : ∏ i : (Σ i, Fin (m.val i)), v i.1 = ∏ j, v (e.symm j).1 :=
    Fintype.prod_equiv e _ _ (fun i => by simp)
  rw [← he,Fintype.prod_sigma]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact Finsupp.prod_fintype _ _ (by simp)

end SarnakK.SimLift
