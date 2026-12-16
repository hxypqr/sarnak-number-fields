module

public import SarnakK.RowSignCompare

/-!
# Weight control under oriented paths of two-step comparisons
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open TwoStep

variable {r k : ℕ} {X Y : Type} {A B D : X → ℝ}
    {E F : X → (Fin r → ℝ) × ℝ} {T : ℝ}

structure Control (A B : X → ℝ) (E : X → (Fin r → ℝ) × ℝ) (T : ℝ) (k : ℕ) : Prop where
  one : 1 ≤ T
  source : ∀ x, 1 ≤ A x
  target : ∀ x, 1 ≤ B x
  forward : ∀ x, B x ≤ T * A x
  backward : ∀ x, A x ≤ T * B x
  left : ∀ x, ‖E x‖ ≤ T * (A x)^k
  right : ∀ x, ‖E x‖ ≤ T * (B x)^k

theorem Control.reverse (h : Control A B E T k) :
    Control B A (fun x => inverse (E x)) T k := by
  refine ⟨h.one,h.target,h.source,h.backward,h.forward,?_,?_⟩
  · intro x
    simpa [Prod.norm_def,inverse] using h.right x
  intro x
  simpa [Prod.norm_def,inverse] using h.left x

theorem Control.substitute (h : Control A B E T k) (f : Y → X) :
    Control (A ∘ f) (B ∘ f) (E ∘ f) T k :=
  ⟨h.one,fun y => h.source (f y),fun y => h.target (f y),fun y => h.forward (f y),
    fun y => h.backward (f y),fun y => h.left (f y),fun y => h.right (f y)⟩

theorem Control.mono (h : Control A B E T k) {T' : ℝ} {k' : ℕ}
    (ht : T ≤ T') (hk : k ≤ k') : Control A B E T' k' := by
  have h₁ := h.one
  have h₂ : 0 ≤ T' := zero_le_one.trans (h₁.trans ht)
  refine ⟨h₁.trans ht,h.source,h.target,?_,?_,?_,?_⟩
  · exact fun x => (h.forward x).trans
      (mul_le_mul_of_nonneg_right ht (zero_le_one.trans (h.source x)))
  · exact fun x => (h.backward x).trans
      (mul_le_mul_of_nonneg_right ht (zero_le_one.trans (h.target x)))
  · intro x
    refine (h.left x).trans ?_
    have := h.source x
    gcongr
  intro x
  refine (h.right x).trans ?_
  have := h.target x
  gcongr

def mergePrice (C T : ℝ) (k : ℕ) : ℝ :=
  T^2 + (2*(T*T^k) + C*(T*T^k)^2)

theorem mergePrice_ge {C : ℝ} (hc : 0 ≤ C) (ht : 1 ≤ T) (k : ℕ) :
    T ≤ mergePrice C T k :=
  (le_self_pow₀ ht (show (2:ℕ) ≠ 0 by decide)).trans (le_add_of_nonneg_right (by positivity))

private theorem merge_one (L : SkewLaw r) {u v : (Fin r → ℝ) × ℝ} {a b : ℝ}
    (hT : 1 ≤ T) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : b ≤ T*a)
    (hu : ‖u‖ ≤ T * a^k) (hv : ‖v‖ ≤ T * b^k) :
    ‖TwoStep.mul L.B u v‖ ≤ mergePrice L.scale T k * a^(k+k) ∧
    ‖TwoStep.mul L.B v u‖ ≤ mergePrice L.scale T k * a^(k+k) := by
  let H := T*T^k*a^k
  have hp : 0 ≤ H := by unfold H; positivity
  have hu' : ‖u‖ ≤ H := hu.trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT))
      (by positivity))
  have hv' : ‖v‖ ≤ H := by
    rw [show H = T * (T*a)^k by unfold H; rw [mul_pow,mul_assoc]]
    exact hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hb) h _)
      (by positivity))
  have small (w : (Fin r → ℝ) × ℝ) (hw : ‖w‖ ≤ H) :
      Small (Set.univ : Set Unit) H (fun _ => w) := by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hw
    exact fun _ _ => hw
  have h1 : 2*H + L.scale*H^2 ≤ mergePrice L.scale T k * a^(k+k) := by
    unfold H mergePrice
    rw [pow_add,add_mul,add_mul]
    refine le_add_of_nonneg_of_le (by positivity) (add_le_add ?_ (le_of_eq (by ring)))
    rw [← mul_assoc,← mul_assoc,← mul_assoc _ (a^k) (a^k)]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha)
  have hh (x y : (Fin r → ℝ) × ℝ) (hx : ‖x‖ ≤ H) (hy : ‖y‖ ≤ H) :
      ‖TwoStep.mul L.B x y‖ ≤ 2*H + L.scale*H^2 := by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
    exact small_product hp L.pos L.bound (small x hx) (small y hy) () (Set.mem_univ _)
  exact ⟨(hh u v hu' hv').trans h1,(hh v u hv' hu').trans h1⟩

theorem Control.compose (L : SkewLaw r) (h : Control A B E T k) (h' : Control B D F T k) :
    Control A D (fun x => TwoStep.mul L.B (E x) (F x)) (mergePrice L.scale T k) (k+k) := by
  have ht := h.one
  have hc := L.pos
  have hbound (a b c : ℝ) (ha : 1 ≤ a) (h : b ≤ T*a) (h' : c ≤ T*b) :
      c ≤ mergePrice L.scale T k * a := by
    refine h'.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
    rw [← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  exact ⟨ht.trans (mergePrice_ge hc ht _),h.source,h'.target,
    fun x => hbound _ _ _ (h.source x) (h.forward x) (h'.forward x),
    fun x => hbound _ _ _ (h'.target x) (h'.backward x) (h.backward x),
    fun x => (merge_one L ht (h.source x) (h.target x) (h.forward x) (h.left x) (h'.left x)).1,
    fun x => (merge_one L ht (h'.target x) (h'.source x) (h'.backward x) (h'.right x)
      (h.right x)).2⟩

end SarnakK.SimLift
