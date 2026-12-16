module

public import SarnakK.DetectKFiltration

/-!
# Degree loss for polynomial differences on the integer ring

A difference of order k in a coordinate of degree d has degree at most
d-k, with the additional condition of exact vanishing for k>d. The
latter cannot be expressed by truncated natural subtraction alone.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Malcev.Terms
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {d k n : ℕ} {f g : 𝓞 K → ℝ}

structure DegreeDrop (e : Coordinates K) (d k : ℕ) (f : 𝓞 K → ℝ) : Prop where
  span : (monomials e (d-k)).Spans f
  vanish : d < k → ∀ x, f x = 0

namespace DegreeDrop

theorem zero (e : Coordinates K) (d k) : DegreeDrop e d k (fun _ => 0) :=
  ⟨monomial_constant e _ _,fun _ _ => rfl⟩

theorem raise (h : DegreeDrop e d k f) (hn : d ≤ n) : DegreeDrop e n k f :=
  ⟨h.span.raise (Nat.sub_le_sub_right hn _),fun ht => h.vanish (hn.trans_lt ht)⟩

theorem add (h : DegreeDrop e d k f) (h' : DegreeDrop e d k g) :
    DegreeDrop e d k (fun x => f x + g x) :=
  ⟨h.span.plus h'.span,fun ht x => by rw [h.vanish ht,h'.vanish ht,add_zero]⟩

theorem scalar (h : DegreeDrop e d k f) (c : ℝ) : DegreeDrop e d k (fun x => c*f x) :=
  ⟨h.span.scalar c,fun ht x => by rw [h.vanish ht,mul_zero]⟩

theorem mul (h : DegreeDrop e d k f) (hg : (monomials e n).Spans g) :
    DegreeDrop e (d+n) k (fun x => f x*g x) := by
  by_cases hd : d < k
  · simp only [h.vanish hd,zero_mul]
    exact zero _ _ _
  exact ⟨(h.span.times hg).raise (by omega),fun ht => by omega⟩

theorem sums {I : Type} (S : Finset I) {F : I → 𝓞 K → ℝ}
    (h : ∀ i ∈ S, DegreeDrop e d k (F i)) :
    DegreeDrop e d k (fun x => ∑ i ∈ S, F i x) :=
  ⟨Spans.sums S fun i hi => (h i hi).span,fun ht x =>
    Finset.sum_eq_zero fun i hi => (h i hi).vanish ht x⟩

theorem translate (hf : (monomials e d).Spans f) (a : 𝓞 K) :
    (monomials e d).Spans (fun x => f (x+a)) := by
  simpa only [AddMonoidHom.id_apply,add_comm a] using hf.affine (AddMonoidHom.id _) a

theorem product_delta {u v : 𝓞 K → ℝ}
    (hf : (monomials e d).Spans f) (hv : (monomials e n).Spans v)
    (h₁ : DegreeDrop e d k (fun x => f x - g x))
    (h₂ : DegreeDrop e n k (fun x => u x - v x)) :
    DegreeDrop e (d+n) k (fun x => f x * u x - g x * v x) := by
  have h₃ := h₂.mul hf
  rw [Nat.add_comm n] at h₃
  convert (h₁.mul hv).add h₃ using 1
  funext x
  ring

theorem affine_delta (e : Coordinates K) (a : 𝓞 K) (j : (affineTerms e).index) :
    DegreeDrop e 1 1 (fun x => ((affineTerms e).value j (x+a):ℝ) -
      ((affineTerms e).value j x:ℝ)) := by
  rcases j with _|j
  · simp only [affineTerms,sub_self]
    exact zero _ _ _
  simp only [affineTerms,map_add,Pi.add_apply,Int.cast_add,add_sub_cancel_left]
  exact ⟨monomial_constant e _ _,fun h => by omega⟩

theorem term_delta (e : Coordinates K) (a : 𝓞 K) (d : ℕ) (i : (monomials e d).index) :
    DegreeDrop e d 1 (fun x => ((monomials e d).value i (x+a):ℝ) -
      ((monomials e d).value i x:ℝ)) := by
  induction d with
  | zero =>
    simp only [monomials,powers,Terms.constant,sub_self]
    exact zero _ _ _
  | succ d ih =>
    obtain ⟨i,j⟩ := i
    have h (x : 𝓞 K) : ((monomials e (d+1)).value (i,j) x:ℝ) =
        ((monomials e d).value i x:ℝ) * ((affineTerms e).value j x:ℝ) :=
      Int.cast_mul _ _
    simp only [h]
    apply product_delta (translate ((monomials e d).term_value i) a) _ (ih i) (affine_delta e a j)
    simpa only [monomials,powers,Terms.product,Terms.constant,one_mul] using
      (monomials e 1).term_value ((),j)

theorem first (hf : (monomials e d).Spans f) (a : 𝓞 K) :
    DegreeDrop e d 1 (fun x => f (x+a) - f x) := by
  obtain ⟨c,rfl⟩ := hf
  simp only [Terms.eval,← Finset.sum_sub_distrib,← mul_sub]
  exact sums _ fun i _ => (term_delta e a d i).scalar (c i)

theorem next (hf : DegreeDrop e d k f) (a : 𝓞 K) :
    DegreeDrop e d (k+1) (fun x => f (x+a) - f x) := by
  have h := first hf.span a
  exact ⟨h.span.raise (by omega),fun ht => h.vanish (by omega)⟩

end DegreeDrop
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
