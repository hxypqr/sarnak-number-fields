module

public import SarnakK.HeckeBridgeJets

/-!
# The translation-invariant leading term as the diagonal of a multilinear map
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
open Interpolation Malcev Hecke OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {s i h j N W q T C B Y u : ℕ} {ρ : ℝ} {P : Finset (𝓞 K)}
    {A : Type} [AddCommGroup A]

open Polynomial

local notation "J" => Fin (Module.finrank ℚ K)

def axis (e : Coordinates K) (l : J) : 𝓞 K →ₗ[ℤ] ℝ where
  toFun x := (e x l:ℝ)
  map_add' _ _ := by simp
  map_smul' z x := by
    change (e (z • x) l:ℝ) = z • (e x l:ℝ)
    rw [map_zsmul,Pi.smul_apply,zsmul_eq_mul,zsmul_eq_mul]
    push_cast
    rfl

theorem term_leading (e : Coordinates K) (j : ℕ) (a : (Terms.monomials e j).index) :
    ∃ v : Fin j → (𝓞 K →ₗ[ℤ] ℝ), ∀ b t, ∃ p : Polynomial ℝ,
      p.natDegree ≤ j ∧ p.coeff j = ∏ i, v i t ∧
      ∀ n : ℕ, ((Terms.monomials e j).value a (b+n • t):ℝ) = p.eval (n:ℝ) := by
  induction j with
  | zero =>
    refine ⟨0,fun _ _ => ⟨1,by simp,by simp,?_⟩⟩
    intro n
    simp [Terms.monomials,Terms.powers,Terms.constant]
  | succ j ih =>
    obtain ⟨a,l⟩ := a
    obtain ⟨v,hv⟩ := ih a
    rcases l with _|l
    · refine ⟨Fin.cons 0 v,?_⟩
      intro b t
      obtain ⟨p,hp,_,he⟩ := hv b t
      refine ⟨p,hp.trans (Nat.le_succ _),?_,?_⟩
      · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp),Fin.prod_univ_succ]
        simp
      intro n
      simpa only [Terms.monomials,Terms.powers,Terms.product,Terms.affineTerms,mul_one] using he n
    refine ⟨Fin.cons (axis e l) v,?_⟩
    intro b t
    obtain ⟨p,hp,hc,he⟩ := hv b t
    refine ⟨p*C (e b l:ℝ) + p*X*C (e t l:ℝ),?_,?_,?_⟩
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (by simp; omega)
      have h : (p * X).natDegree ≤ j+1 := natDegree_mul_le.trans (by simp; omega)
      exact natDegree_mul_le.trans (by simpa only [natDegree_C,add_zero] using h)
    · rw [coeff_add,coeff_mul_C,coeff_mul_C,coeff_mul_X,
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp),zero_mul,zero_add,hc,Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,axis,LinearMap.coe_mk,AddHom.coe_mk]
      exact mul_comm _ _
    intro n
    simp only [Terms.monomials,Terms.powers,Terms.product,Terms.affineTerms,Int.cast_mul,
      eval_add,eval_mul,eval_C,eval_X,map_add,map_nsmul,Pi.add_apply,Pi.smul_apply,
      Int.cast_add] at he ⊢
    simp only [nsmul_eq_mul,Int.cast_mul,Int.cast_natCast] at he ⊢
    rw [he]
    ring

theorem leading {f : 𝓞 K → ℝ} (hf : (Terms.monomials e j).Spans f) :
    ∃ M : MultilinearMap ℤ (fun _ : Fin j => 𝓞 K) ℝ, ∀ b t, ∃ p : Polynomial ℝ,
      p.natDegree ≤ j ∧ p.coeff j = M (fun _ => t) ∧
      ∀ n : ℕ, f (b+n • t) = p.eval (n:ℝ) := by
  obtain ⟨c,rfl⟩ := hf
  choose v hv using term_leading e j
  refine ⟨∑ a, c a • (MultilinearMap.mkPiAlgebra ℤ (Fin j) ℝ).compLinearMap (v a),?_⟩
  intro b t
  choose p hp hc he using fun a => hv a b t
  refine ⟨∑ a, C (c a) * p a,?_,?_,?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun a _ =>
      natDegree_mul_le.trans (by simpa only [natDegree_C,zero_add] using hp a)
  · simp only [finsetSum_coeff,coeff_C_mul,hc,sum_apply,
      smul_apply,smul_eq_mul]
    rfl
  intro n
  simp only [Terms.eval,eval_finsetSum,eval_mul,eval_C,he]

theorem Form.multilinear {f : 𝓞 K → ℝ} (hf : Form e j f) :
    ∃ M : MultilinearMap ℤ (fun _ : Fin j => 𝓞 K) ℝ, ∀ x, f x = M (fun _ => x) := by
  obtain ⟨M,hM⟩ := leading hf.1
  refine ⟨M,?_⟩
  intro x
  obtain ⟨p,_,hp,he⟩ := hM 0 x
  have h : p = monomial j (f x) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n,rfl⟩
    change p.eval (n:ℝ) = _
    rw [← he,zero_add,hf.2,eval_monomial,mul_comm]
  rwa [h,coeff_monomial_same] at hp

end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
