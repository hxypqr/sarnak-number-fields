module

public import SarnakK.HeckeBridgeTransportLayerList
public import SarnakK.HeckeBridgeGridValues
public import SarnakK.HeckeBridgeRayValues
public import SarnakK.MarkWaveDegree

/-!
# Homogeneous coordinates of an additive layer of the path group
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

def Form (e : Coordinates K) (j : ℕ) (f : 𝓞 K → ℝ) : Prop :=
  (Terms.monomials e j).Spans f ∧ ∀ t (n : ℕ), f (n • t) = n^j * f t

/-- The determining set includes the direction representing the unit
of the number field. No integrality assumption on that direction in
a particular coordinate of the chosen basis is needed. -/
def Samples (e : Coordinates K) (s : ℕ) (t : 𝓞 K) : Prop :=
  t = 1 ∨ t = 0 ∨ PositiveBox e (s+1) t

theorem samples_ext {f g : 𝓞 K → ℝ} (hf : Form e j f) (hg : Form e j g)
    (hj : j ≤ s) (he : ∀ t, Samples e s t → f t = g t) : f = g := by
  let u := fun t => (f t - g t : ℝ)
  have h : (Terms.monomials e s).Spans u := by
    have h' := (hf.1.raise hj).plus ((hg.1.raise hj).scalar (-1))
    simpa only [u,sub_eq_add_neg,neg_one_mul] using h'
  have h₀ : Profile e (fun x : ℝ => fun _ : Unit => x) s u := fun _ => h
  have h₁ : GridValues e (fun x : ℝ => fun _ : Unit => x) (s+1) 0 u := by
    intro t ht
    simp [u,he t (Or.inr (Or.inr ht))]
  funext t
  let m := ⌈‖rawTime e t‖⌉₊
  have hm : (m:ℝ) ≤ (m:ℝ)*(s+1:ℕ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_pos s)
  have hv := h₁.box h₀ le_rfl (Nat.cast_nonneg _) le_rfl hm t (Nat.le_ceil _)
  have hx := (norm_le_pi_norm (fun _ : Unit => u t) ()).trans hv
  rw [mul_zero] at hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hx (norm_nonneg _)))

theorem Form.constant {f : 𝓞 K → ℝ} (hf : Form e 0 f) (t : 𝓞 K) : f t = f 0 := by
  simpa using (hf.2 t 0).symm

/-- The dimensions may vary with the degree. The additive group
itself can be an abstract quotient with explicit homogeneous sections. -/
structure Jet (e : Coordinates K) (s : ℕ) (A : Type) [AddCommGroup A] where
  I : ℕ → Type
  [finite : ∀ j, Fintype (I j)]
  coeff : ∀ j, I j → A →+ (𝓞 K → ℝ)
  form : ∀ j a x, Form e j (coeff j a x)
  degree : ∀ j, s < j → ∀ a x, coeff j a x = 0
  unique : ∀ x, (∀ j a, coeff j a x = 0) → x = 0
  lift : ∀ j ≤ s, ∀ f : I j → 𝓞 K → ℝ, (∀ a, Form e j (f a)) →
    ∃ x, (∀ a, coeff j a x = f a) ∧ (∀ k, j ≠ k → ∀ a, coeff k a x = 0)

attribute [instance] Jet.finite

namespace Jet
variable (J : Jet e s A)

def Supports (j : ℕ) (x : A) : Prop := ∀ k, j < k → ∀ a, J.coeff k a x = 0

def Small (N W : ℕ) (x : A) : Prop :=
  ∀ j a t, Samples e s t → (N:ℝ)^j * |J.coeff j a x t| ≤ W

def Rational (q : ℕ) (x : A) : Prop :=
  ∀ j a t, Denom q (J.coeff j a x t)

def sizes (N W q : ℕ) : Sizes A := ⟨J.Small N W,J.Rational q⟩

theorem supports (x : A) : J.Supports s x := fun k hk a => J.degree k hk a x

variable [∀ d, Fintype (PrimeAlphabet P d)]

/-- The action on the leading degree is untwisted. The lower
homogeneities can be mixed by the translation part of the affine map. -/
structure Action (P : Finset (𝓞 K)) (N h C : ℕ)
    (M : ∀ d : ↥P, PrimeAlphabet P d → A →+ A) : Prop where
  leading : ∀ d r j x, J.Supports j x → ∀ a t,
    J.coeff j a (M d r x) t = J.coeff j a x (d.val * t)
  smooth : ∀ d r W x, J.Small N W x → J.Small h (C*W) (M d r x)
  rational : ∀ d r q x, J.Rational q x → J.Rational (C*q) (M d r x)

end Jet

end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
