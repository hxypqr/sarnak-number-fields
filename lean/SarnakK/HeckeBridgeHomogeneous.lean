module

public import SarnakK.HeckeBridgeCoefficientGrid
public import SarnakK.HeckeBridgeMultilinear

/-!
# Homogeneous parts of every polynomial on the full lattice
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
variable {f g : 𝓞 K → ℝ} {d l m : ℕ}

def part (d j : ℕ) : (𝓞 K → ℝ) →ₗ[ℝ] (𝓞 K → ℝ) where
  toFun f t := blend d j (fun n => f (n • t))
  map_add' f g := by
    funext t
    simp only [blend,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a f := by
    funext t
    simp only [blend,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc]

omit [NumberField K] in
theorem part_eval (f : 𝓞 K → ℝ) (d j : ℕ) (t : 𝓞 K) :
    part d j f t = blend d j (fun n => f (n • t)) := rfl

omit [NumberField K] in
theorem part_eq {P : Polynomial ℝ} {t : 𝓞 K}
    (hp : P.natDegree ≤ d) (h : ∀ n : ℕ, f (n • t) = P.eval (n:ℝ)) (j : ℕ) :
    part d j f t = P.coeff j := blend_coeff hp h j

theorem parts_recover (hf : (Terms.monomials e d).Spans f) :
    ∑ j ∈ Finset.range (d+1), part d j f = f := by
  funext t
  obtain ⟨p,hp,he⟩ := hf.rays 0 t
  simp only [zero_add] at he
  have h := he 1
  rw [one_smul,Nat.cast_one,eval_range hp] at h
  simpa only [Finset.sum_apply,part_eq hp he,one_pow,mul_one] using h.symm

theorem part_vanish (hf : (Terms.monomials e l).Spans f) (hl : l ≤ d) (hj : l < j) :
    part d j f = 0 := by
  funext t
  obtain ⟨p,hp,he⟩ := hf.rays 0 t
  simp only [zero_add] at he
  exact (part_eq (hp.trans hl) he j).trans (coeff_eq_zero_of_natDegree_lt (hp.trans_lt hj))

theorem part_independent (hf : (Terms.monomials e l).Spans f) (hl : l ≤ d) (j : ℕ) :
    part d j f = part l j f := by
  funext t
  obtain ⟨p,hp,he⟩ := hf.rays 0 t
  simp only [zero_add] at he
  exact (part_eq (hp.trans hl) he j).trans (part_eq hp he j).symm

theorem Form.part (hf : Form e l f) (hl : l ≤ d) (j : ℕ) :
    Transport.part d j f = if l = j then f else 0 := by
  funext t
  rw [part_eval]
  simp only [hf.2,mul_comm _ (f t),blend_moment hl,ite_apply,Pi.zero_apply]

theorem term_form (e : Coordinates K) (d : ℕ) (a : (Terms.monomials e d).index) :
    ∃ l ≤ d, Form e l (fun t => ((Terms.monomials e d).value a t:ℝ)) := by
  induction d with
  | zero =>
    refine ⟨0,le_rfl,(Terms.monomials e 0).term_value a,?_⟩
    intro t n
    simp [Terms.monomials,Terms.powers,Terms.constant]
  | succ d ih =>
    obtain ⟨a,i⟩ := a
    obtain ⟨l,hl,hf⟩ := ih a
    rcases i with _|i
    · refine ⟨l,hl.trans (Nat.le_succ _),?_⟩
      simpa only [Terms.monomials,Terms.powers,Terms.product,Terms.affineTerms,mul_one] using hf
    refine ⟨l+1,Nat.succ_le_succ hl,?_,?_⟩
    · simpa only [Terms.monomials,Terms.powers,Terms.product,Int.cast_mul] using
        hf.1.mul ((Terms.affineTerms e).term_value (some i))
    intro t n
    have he := hf.2 t n
    simp only [Terms.monomials,Terms.powers,Terms.product,Terms.affineTerms,Int.cast_mul,
      map_nsmul,Pi.smul_apply] at he ⊢
    rw [he,pow_succ]
    simp only [nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
    ring

theorem part_form (hf : (Terms.monomials e d).Spans f) (j : ℕ) : Form e j (part d j f) := by
  obtain ⟨c,rfl⟩ := hf
  let a := Terms.monomials e d
  let y (i : a.index) (t : 𝓞 K) : ℝ := a.value i t
  have hy (i) : Form e j (part d j (y i)) := by
    obtain ⟨l,hl,h⟩ := term_form e d i
    rw [show y i = _ from rfl,h.part hl]
    split
    · rename_i he; subst l; exact h
    exact ⟨Terms.monomial_constant e j 0,by simp⟩
  have hx : a.eval c = ∑ i, c i • y i := by
    funext t
    simp [y,Terms.eval]
    rfl
  rw [hx,map_sum]
  simp only [map_smul]
  constructor
  · rw [show (∑ i, c i • part d j (y i)) = fun t => ∑ i, c i * part d j (y i) t by
      funext t; simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]]
    exact Terms.Spans.sums Finset.univ (f := fun i x => c i * part d j (y i) x)
      (fun i _ => (hy i).1.scalar (c i))
  intro t n
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,(hy _).2,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring


theorem part_affine (hf : (Terms.monomials e j).Spans f) (hj : j ≤ d)
    (b t : 𝓞 K) (p : 𝓞 K →+ 𝓞 K) :
    part d j (fun x => f (b+p x)) t = part d j f (p t) := by
  obtain ⟨M,hM⟩ := leading hf
  obtain ⟨P,hp,hP,he⟩ := hM b (p t)
  obtain ⟨Q,hq,hQ,he'⟩ := hM 0 (p t)
  simp only [zero_add] at he'
  rw [part_eq (hp.trans hj) (fun n => by rw [map_nsmul,he]),
    part_eq (hq.trans hj) he',hP,hQ]

theorem truncate_degree (hf : (Terms.monomials e d).Spans f)
    (h : ∀ l, j < l → part d l f = 0) : (Terms.monomials e j).Spans f := by
  have H (l) : (Terms.monomials e j).Spans (part d l f) := by
    rcases le_or_gt l j with hl|hl
    · exact (part_form hf l).1.raise hl
    rw [h _ hl]
    exact Terms.monomial_constant e j 0
  have h' := Terms.Spans.sums (Finset.range (d+1)) (f := fun l => part d l f) (fun l _ => H l)
  rw [← parts_recover hf]
  convert h' using 1
  funext t
  rw [Finset.sum_apply]

end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
