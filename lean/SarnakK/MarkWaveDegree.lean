module

public import SarnakK.MarkWaveWeighted
public import SarnakK.MarkWaveCylinder

/-!
# Exact multiplication of coordinate polynomials

The basis consists of ordered products of affine terms. Concatenating
two basis indices adds their lengths, including the empty product.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev.Terms
open NumberField
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {d n : ℕ} {f g : 𝓞 K → ℝ}

theorem concat_index (i : (monomials e d).index) (j : (monomials e n).index) :
    ∃ l : (monomials e (d+n)).index, ∀ x, (monomials e (d+n)).value l x =
      (monomials e d).value i x * (monomials e n).value j x := by
  induction n with
  | zero => exact ⟨i,fun x => (mul_one _).symm⟩
  | succ n ih =>
    obtain ⟨j,k⟩ := j
    obtain ⟨l,hl⟩ := ih j
    refine ⟨(l,k),fun x => ?_⟩
    change (monomials e (d+n)).value l x * _ = _ * ((monomials e n).value j x * _)
    rw [hl,mul_assoc]

theorem term_value (P : Terms e) (i : P.index) : P.Spans (fun x => (P.value i x:ℝ)) := by
  refine ⟨Pi.single i 1,?_⟩
  funext x
  simp [eval,Pi.single_apply]

theorem Spans.times (hf : (monomials e d).Spans f) (hg : (monomials e n).Spans g) :
    (monomials e (d+n)).Spans (fun x => f x * g x) := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  have h (i : (monomials e d).index) :
      (monomials e (d+n)).Spans (fun x => ((monomials e d).value i x:ℝ) *
        (monomials e n).eval b x) := by
    have hh (j : (monomials e n).index) :
        (monomials e (d+n)).Spans (fun x => ((monomials e d).value i x:ℝ) *
          ((monomials e n).value j x:ℝ)) := by
      obtain ⟨l,hl⟩ := concat_index i j
      simpa only [hl,Int.cast_mul] using (monomials e (d+n)).term_value l
    have hs := (monomials e (d+n)).linear_combination b _ hh
    simpa only [eval,Finset.mul_sum,mul_left_comm ((monomials e d).value i _:ℝ)] using hs
  have hs := (monomials e (d+n)).linear_combination a _ h
  simpa only [eval,Finset.sum_mul,mul_assoc] using hs

theorem Spans.nat_power (hf : (monomials e d).Spans f) (k : ℕ) :
    (monomials e (k*d)).Spans (fun x => f x ^ k) := by
  induction k with
  | zero => simpa only [zero_mul,pow_zero,monomials,powers] using spans_const e 1
  | succ k ih => simpa only [Nat.succ_mul,pow_succ] using ih.times hf

theorem monomial_constant (e : Coordinates K) (n : ℕ) (x : ℝ) :
    (monomials e n).Spans (fun _ => x) :=
  Spans.raise (d := 0) (spans_const e x) (Nat.zero_le _)

theorem Spans.scalar (hf : (monomials e d).Spans f) (c : ℝ) :
    (monomials e d).Spans (fun x => c*f x) := by
  simpa only [zero_add] using (monomial_constant e 0 c).times hf

theorem Spans.products {I : Type} {f : I → 𝓞 K → ℝ} {w : I → ℕ} (J : Finset I)
    (hf : ∀ i, (monomials e (w i)).Spans (f i)) :
    (monomials e (∑ i ∈ J, w i)).Spans (fun x => ∏ i ∈ J, f i x) := by
  induction J using Finset.induction_on with
  | empty => simpa using monomial_constant e 0 1
  | @insert i J hi ih =>
    simpa only [Finset.sum_insert hi,Finset.prod_insert hi] using (hf i).times ih

theorem Spans.sums {I : Type} {f : I → 𝓞 K → ℝ} (J : Finset I)
    (hf : ∀ i ∈ J, (monomials e d).Spans (f i)) :
    (monomials e d).Spans (fun x => ∑ i ∈ J, f i x) := by
  induction J using Finset.induction_on with
  | empty => simpa using monomial_constant e d 0
  | @insert i J hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self ..)).plus
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end SarnakK.Malcev.Terms
