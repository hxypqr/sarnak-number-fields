module

public import SarnakK.RealizeKStepBias
public import SarnakK.RealizeKStepSupport

/-!
# Passing from a positive cyclic bias to a biased integer quadruple
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Step

variable {N : ℕ} {H : Finset (G N)} {w : G N → ℤ → ℂ} {d k h x : G N}

def product (N : ℕ) (W : ℤ → ℤ → ℂ) (i j l n : ℤ) :=
  if overlap N i j l n then W i n * W (j+l-i) (n+i-l) *
    conj (W j n * W l (n+i-l)) else 0

def pattern (W : ℤ → ℤ → ℂ) (N : ℕ) (p : ℤ × ℤ × ℤ) :=
  ‖𝔼 n ∈ positiveInterval N, product N W p.1 p.2.1 p.2.2 n‖

def triple (p : G N × G N × G N) :=
  (shift p.2.2,shift (p.2.2+p.1),shift (p.2.2+p.2.1))

theorem Active.evaluate (a : Active H d k h x) (hv : ∀ t ∈ H, valid t)
    (w : G N → ℤ → ℂ) :
    Derivative.parallelogram (mask H w) d k h x =
      product N (w ∘ modMap N) (shift h) (shift (h+d)) (shift (h+k)) (point x) := by
  rw [product,ite_eq_left a.overlap,← a.relation,← a.translation,
    Derivative.parallelogram,Derivative.difference,Derivative.difference]
  simp only [Function.comp_apply,(shift_valid (hv _ a.i)).2,(shift_valid (hv _ a.j)).2,
    (shift_valid (hv _ a.l)).2,(shift_valid (hv _ a.m)).2]
  rw [mask,ite_eq_left ⟨a.m,a.other,a.fourth⟩,mask,ite_eq_left ⟨a.l,a.other,a.third⟩,
    mask,ite_eq_left ⟨a.j,a.root,a.second⟩,mask,ite_eq_left ⟨a.i,a.root,a.first⟩]
  simp only [map_mul,starRingEnd_self_apply]
  ring

theorem Active.extend (a : Active H d k h x) (hv : ∀ t ∈ H, valid t)
    (w : G N → ℤ → ℂ) :
    Derivative.parallelogram (mask H w) d k h =
      extendZero (positiveInterval N) (modMap N)
        (product N (w ∘ modMap N) (shift h) (shift (h+d)) (shift (h+k))) := by
  funext y
  by_cases hy : inside y
  · obtain ⟨n,hn,rfl⟩ := hy
    rw [extendZero_apply (preserved N) _ hn]
    by_cases ho : Step.overlap N (shift h) (shift (h+d)) (shift (h+k)) n
    · have h' := (active_of_overlap a.i a.j a.l a.m hv ho).evaluate hv w
      rwa [point_mod hn] at h'
    rw [product,ite_eq_right ho]
    by_contra he
    have h' := (parallelogram_support he).overlap
    rw [point_mod hn] at h'
    exact ho h'
  have he : Derivative.parallelogram (mask H w) d k h y = 0 := by
    by_contra hn
    exact hy (parallelogram_support hn).root
  unfold inside at hy
  rw [he,extendZero,dite_eq_right hy]

variable [NeZero N]

theorem active_of_bias (hb : 0 < Derivative.bias (mask H w) (d,k,h)) :
    ∃ x, Active H d k h x := by
  by_contra! hn
  have he (x : G N) : Derivative.parallelogram (mask H w) d k h x = 0 :=
    of_not_not fun hp => hn x (parallelogram_support hp)
  simp only [Derivative.bias,he,Fintype.expect_const,norm_zero,lt_self_iff_false] at hb

theorem integer_bias (hv : ∀ t ∈ H, valid t)
    (hb : 0 < Derivative.bias (mask H w) (d,k,h)) :
    Derivative.bias (mask H w) (d,k,h) =
      pattern (w ∘ modMap N) N (triple (d,k,h)) / 2 := by
  obtain ⟨x,hx⟩ := active_of_bias hb
  simp only [Derivative.bias,hx.extend hv w,extend_average,norm_div,Complex.norm_ofNat,
    pattern,triple]

end SarnakK.Hecke.CoordinateInverse.Step
