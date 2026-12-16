module

public import SarnakK.RaisingBridgeRationalForm
public import SarnakK.RaisingBridgeIntegerHeight

/-!
# Horizontal forms from real polynomial characters

Integrality on a finite grid is sufficient. The interpolation identity
over the rationals extends to real coefficients term by term.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open MvPolynomial

theorem integer_grid_lift (ι : Type) [Fintype ι] (s : ℕ) (P : MvPolynomial ι ℝ)
    (hd : P.totalDegree ≤ s)
    (hi : ∀ x : ι → ℝ, (∀ i, ∃ n : ℕ, n ≤ s ∧ x i = n) → ∃ z : ℤ, eval x P = z) :
    ∃ Q : MvPolynomial ι ℚ, MvPolynomial.map (algebraMap ℚ ℝ) Q = P := by
  obtain ⟨Ω,hΩ,v,q,hv,hq⟩ := integer_interpolation ι s
  let F := algebraMap ℚ ℝ
  let u (a : Ω) := F ∘ v a
  let R (a : Ω) := MvPolynomial.map F (q a)
  have h₁ (m) (hm : m ∈ P.support) :
      monomial m (P.coeff m) = ∑ a, C (eval (u a) (monomial m (P.coeff m))) * R a := by
    have hdeg : (monomial m (1:ℚ)).totalDegree ≤ s :=
      (totalDegree_monomial_le m 1).trans ((le_totalDegree hm).trans hd)
    have he := congrArg (MvPolynomial.map F) (hq _ hdeg)
    simp only [map_sum,map_mul,MvPolynomial.map_C,map_monomial,map_one] at he
    simp only [eval₂_comp F,eval₂_monomial,map_one,one_mul] at he
    calc
      _ = C (P.coeff m) * monomial m (1:ℝ) := by rw [C_mul_monomial,mul_one]
      _ = _ := by
        rw [he,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [eval_monomial,← mul_assoc,← map_mul]
  have h₂ : P = ∑ a, C (eval (u a) P) * R a := by
    calc
      P = ∑ m ∈ P.support, monomial m (P.coeff m) := P.as_sum
      _ = ∑ m ∈ P.support, ∑ a, C (eval (u a) (monomial m (P.coeff m))) * R a :=
        Finset.sum_congr rfl h₁
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_mul,← map_sum,← map_sum,← P.as_sum]
  have hh (a : Ω) : ∃ z : ℤ, eval (u a) P = z := by
    apply hi
    intro i
    obtain ⟨n,hn,he⟩ := hv a i
    exact ⟨n,hn,by simp [u,he]⟩
  choose z hz using hh
  refine ⟨∑ a, C (z a:ℚ) * q a,?_⟩
  conv_rhs => rw [h₂]
  simp only [hz,map_sum,map_mul,map_intCast,R,F]

theorem integer_grid_rational (ι : Type) [Fintype ι] (s : ℕ) (P : MvPolynomial ι ℝ)
    (hd : P.totalDegree ≤ s) (D : ℕ) (hD : 1 ≤ D)
    (hi : ∀ x : ι → ℝ, (∀ i, ∃ n : ℕ, n ≤ s ∧ x i = n) →
      ∃ z : ℤ, eval x P = z ∧ |(z:ℝ)| ≤ D) :
    ∃ Q : MvPolynomial ι ℚ, PolySize s ((integer_height ι s).choose*D) Q ∧
      ∀ x, eval x P = Q.eval₂ (algebraMap ℚ ℝ) x := by
  obtain ⟨Q,hQ⟩ := integer_grid_lift ι s P hd (fun x hx => (hi x hx).imp fun _ h => h.1)
  have he (x) : eval x P = Q.eval₂ (algebraMap ℚ ℝ) x := by rw [← hQ,eval_map]
  have hq : Q.totalDegree ≤ s := by
    apply Finset.sup_le
    intro m hm
    refine (le_totalDegree (p := P) ?_).trans hd
    rw [← hQ,mem_support_iff,coeff_map]
    exact (map_ne_zero (algebraMap ℚ ℝ)).mpr (mem_support_iff.mp hm)
  refine ⟨Q,(integer_height ι s).choose_spec.2 Q hq D hD ?_,he⟩
  intro x hx
  rw [← he]
  exact hi x hx

namespace HorizontalForm

variable {p : Presentation} {M : Realization p} {s D : ℕ}

theorem of_grid {χ : M.G → ℝ} (ha : ∀ x y, χ (x*y) = χ x + χ y)
    (hn : ∃ x, χ x ≠ 0) {P : MvPolynomial (Fin p.dim) ℝ} (hd : P.totalDegree ≤ s)
    (he : ∀ x, χ x = eval (M.law.coord x) P)
    (hD : 1 ≤ D) (hc : (integer_height (Fin p.dim) s).choose ≤ D)
    (hi : ∀ x : Space p.dim, (∀ i, ∃ n : ℕ, n ≤ s ∧ x i = n) →
      ∃ z : ℤ, χ (M.law.coord.symm x) = z ∧ |(z:ℝ)| ≤ D) :
    ∃ (b : ℕ) (w : HorizontalForm M s ((D^2)^clearExponent p.dim s)),
      0 < b ∧ b ≤ (D^2)^((s+1)^p.dim) ∧ ∀ x, w.value x = b * χ x := by
  obtain ⟨Q,hQ,hv⟩ := integer_grid_rational _ s P hd D hD (by
    intro x hx
    simpa only [he,Equiv.apply_symm_apply] using hi x hx)
  exact rational ha hn
    (hQ.mono le_rfl (by rw [pow_two]; exact Nat.mul_le_mul_right D hc))
    (fun x => (he x).trans (hv _)) (pow_pos hD 2)

end HorizontalForm
end SarnakK.PrimeTransfer
