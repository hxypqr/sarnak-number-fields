module

public import SarnakK.CornerExpansion

/-!
# A pointwise completion error gives a bound for the correlation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.DifferenceLaw
open Finset Filter
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {n : ℕ}

theorem Law.abs_avg {I : Type} (μ : Law I) (f : I → ℝ) :
    |μ.avg f| ≤ μ.avg (fun i => |f i|) := by
  simp only [Law.avg,Fintype.expect_eq_sum_div_card,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

variable [Fintype G]

theorem steps_bound (n : ℕ) {f g : List G → ℝ}
    (h : ∀ t, t.length = n → |f t| ≤ g t) :
    |(steps (draws G n)).avg f| ≤ (steps (draws G n)).avg g := by
  apply (Law.abs_avg _ _).trans
  have he : (steps (draws G n)).avg (fun t => |f t|) =
      (steps (draws G n)).avg (fun t => min |f t| (g t)) := by
    apply steps_congr
    intro t ht
    exact (min_eq_left (h t (by simpa [draws] using ht))).symm
  rw [he]
  exact Law.mono _ fun _ => min_le_right _ _

theorem masked_error (C : Finset G) (x : G) (s : ℕ) {y r : ℝ} {a : List G → ℝ}
    (h : ∀ t : List G, t.length = s → (∀ u ∈ t, x+u ∈ C) → |y - a t| ≤ r) :
    |gateMass C ^ s * y -
      (steps (draws G s)).avg (fun t => singletonMask C t x * a t)| ≤ gateMass C ^ s * r := by
  rw [← singletonMask_avg C x s]
  simp only [Law.avg,Finset.expect_mul,← Finset.expect_sub_distrib]
  apply steps_bound s (f := fun t => singletonMask C t x*y - singletonMask C t x*a t)
    (g := fun t => singletonMask C t x*r)
  intro t ht
  by_cases hp : ∀ u ∈ t, x+u ∈ C
  · have hh : singletonMask C t x = 1 := ite_eq_left hp
    simpa only [hh,one_mul] using h t ht hp
  have hh : singletonMask C t x = 0 := ite_eq_right hp
  simp [hh]

set_option maxHeartbeats 1000000 in
theorem completion_error (C : Finset G) (s : ℕ) (f w : G → ℂ)
    (r : G → ℝ) (D : List G → G → ℂ)
    (h : ∀ x t, t.length = s → (∀ u ∈ t, x+u ∈ C) →
      |(f x * w x).re - (f x * D t x).re| ≤ r x) :
    gateMass C ^ s * (|(uniform G).avg (fun x => (f x * w x).re)| - (uniform G).avg r) ≤
      |against (draws G s) f (fun t x => (singletonMask C t x : ℂ) * D t x)| := by
  let a (x : G) (t : List G) := singletonMask C t x * (f x * D t x).re
  let b (x : G) := gateMass C ^ s * (f x * w x).re - (steps (draws G s)).avg (a x)
  have hb : |(uniform G).avg b| ≤ (uniform G).avg (fun x => gateMass C ^ s * r x) :=
    ((uniform G).abs_avg b).trans ((uniform G).mono fun x =>
      masked_error C x s (a := fun t => (f x * D t x).re) (h x))
  have he : against (draws G s) f (fun t x => (singletonMask C t x : ℂ) * D t x) =
      (uniform G).avg (fun x => (steps (draws G s)).avg (a x)) := by
    rw [against,Law.swap]
    refine Law.congr _ fun x => Law.congr _ fun t => ?_
    unfold a
    rw [mul_left_comm,Complex.re_ofReal_mul]
  rw [he,mul_sub]
  have hp : 0 ≤ gateMass C ^ s := by unfold gateMass; positivity
  rw [← abs_of_nonneg hp,← abs_mul,abs_of_nonneg hp]
  have hh := abs_sub_abs_le_abs_sub (gateMass C ^ s * (uniform G).avg (fun x => (f x*w x).re))
    ((uniform G).avg (fun x => (steps (draws G s)).avg (a x)))
  simp only [b,uniform_avg,Finset.expect_sub_distrib,← Finset.mul_expect] at hb
  exact sub_le_comm.mp (hh.trans hb)

end SarnakK.DifferenceLaw
