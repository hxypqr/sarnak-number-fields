module

public import Mathlib

/-!
# Budget for a significant overlap graph

Here x, h, q are the d-th powers of the ambient, local and large
prime scales. The lower ambient and local volumes are x/q and h/q.
The parameter r counts prime labels. A single threshold controls
weak edges, diagonal pairs and the discrepancy.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer

variable {x h q r n e a v g C D M s δ θ : ℝ}

theorem graph_cost (hx : 0 ≤ x) (hq : 0 < q)
    (hr : 0 ≤ r) (hD : 0 ≤ D) (hC : 0 ≤ C) (ht : 0 ≤ θ)
    (hdiag : 1 ≤ θ*r) (hn : n*h ≤ C*x) (he : e ≤ θ*(x/q)*r^2)
    (hg : g*h ≤ θ*x*r^2) :
    e + n*r*(D*(h/q)) + n*r*r*(θ*(h/q)) + g*(D*(h/q)) ≤
      (1+C)*(1+D)*θ*(x/q)*r^2 := by
  have h₁ : n*r*(D*(h/q)) ≤ C*D*θ*(x/q)*r^2 := by
    calc
      _ = n*h*(r*D/q) := by ring
      _ ≤ C*x*(r*D/q) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ ≤ C*x*(r*D/q)*(θ*r) := le_mul_of_one_le_right (by positivity) hdiag
      _ = _ := by ring
  have h₂ : n*r*r*(θ*(h/q)) ≤ C*θ*(x/q)*r^2 := by
    calc
      _ = n*h*(r^2*θ/q) := by ring
      _ ≤ C*x*(r^2*θ/q) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by ring
  have h₃ : g*(D*(h/q)) ≤ D*θ*(x/q)*r^2 := by
    calc
      _ = g*h*(D/q) := by ring
      _ ≤ θ*x*r^2*(D/q) := mul_le_mul_of_nonneg_right hg (by positivity)
      _ = _ := by ring
  exact (add_le_add (add_le_add (add_le_add he h₁) h₂) h₃).trans_eq (by ring)

theorem graph_budget (hx : 0 ≤ x) (hq : 0 < q)
    (hr : 0 ≤ r) (ha : 0 < a) (hv : 0 ≤ v) (hM : 0 ≤ M)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (ht : 0 ≤ θ) (hd : 0 ≤ δ)
    (hdiag : 1 ≤ θ*r) (hn : n*h ≤ C*x) (he : e ≤ θ*(x/q)*r^2)
    (hg : g*h ≤ θ*x*r^2) (hν : v ≤ M*(x/q)) (hcard : r ≤ 3*a*q)
    (hθ : 9*M*(1+C)*(1+D)*θ ≤ δ^2)
    (henergy : (a*s)^2 ≤ v*(e + n*r*(D*(h/q)) + n*r*r*(θ*(h/q)) + g*(D*(h/q)))) :
    s ≤ δ*x := by
  have hcost := graph_cost hx hq hr hD hC ht hdiag hn he hg
  have h : (a*s)^2 ≤ (a*(δ*x))^2 := by
    calc
      _ ≤ v*((1+C)*(1+D)*θ*(x/q)*r^2) :=
        henergy.trans (mul_le_mul_of_nonneg_left hcost hv)
      _ ≤ M*(x/q)*((1+C)*(1+D)*θ*(x/q)*(3*a*q)^2) :=
        mul_le_mul hν (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hcard 2)
          (by positivity)) (by positivity) (by positivity)
      _ = 9*M*(1+C)*(1+D)*θ*(a*x)^2 := by field_simp; ring
      _ ≤ δ^2*(a*x)^2 := mul_le_mul_of_nonneg_right hθ (sq_nonneg _)
      _ = _ := by ring
  exact le_of_mul_le_mul_left (le_of_sq_le_sq h (by positivity)) ha

end SarnakK.PrimeTransfer
