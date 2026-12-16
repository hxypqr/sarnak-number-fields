module

public import SarnakK.HeckeBridgeInverseMod

/-!
# Period-preserving extension and right-lattice substitution
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

variable {Γ : Subgroup G} {Λ : Subgroup H} {ι : H →* G}
variable {p b a : 𝓞 K} {q : ℕ}

/-- Right translation of a left coset requires a conjugation condition.
Normality of the lattice is not used. -/
def Compatible (ι : H →* G) (Λ : Subgroup H) (Γ : Subgroup G) (r : G) : Prop :=
  ∀ h ∈ Λ, r⁻¹ * ι h * r ∈ Γ

def substitute (l r : G) (h : Compatible ι Λ Γ r) : H ⧸ Λ → G ⧸ Γ :=
  Quotient.map' (fun y => l * ι y * r) (by
    intro x y he
    rw [QuotientGroup.leftRel_apply] at he ⊢
    have ha := h _ he
    rw [map_mul,map_inv] at ha
    convert ha using 1
    group)

theorem substitute_mk (l r : G) (h : Compatible ι Λ Γ r) (x : H) :
    substitute l r h (x : H ⧸ Λ) = ((l * ι x * r : G) : G ⧸ Γ) := rfl

def PeriodicCosets (Γ : Subgroup G) (q : ℕ) (f : 𝓞 K → G) : Prop :=
  ∀ x y, reduceMod K q x = reduceMod K q y → (f x : G ⧸ Γ) = (f y : G ⧸ Γ)

def residual (p b : 𝓞 K) (R γ : 𝓞 K → G) (t : 𝓞 K) :=
  (R (b+p*t))⁻¹ * γ t

def extendRight (a b : 𝓞 K) (R τ : 𝓞 K → G) (n : 𝓞 K) :=
  R n * τ (a*(n-b))

variable {R γ : 𝓞 K → G}

theorem extendRight_coset (ha : ResidueInverse p q a)
    (ht : PeriodicCosets Γ q (residual p b R γ)) (t : 𝓞 K) :
    ((extendRight a b R (residual p b R γ) (b+p*t) : G) : G ⧸ Γ) = (γ t : G ⧸ Γ) := by
  have h := ht _ _ (ha.left b t)
  unfold extendRight
  exact (QuotientGroup.mk_mul_left_cancel_iff (a := R (b+p*t))).mpr h |>.trans
    (by rw [residual,mul_inv_cancel_left])

omit [NumberField K] in
theorem extendRight_project (φ : G →* B)
    (hγ : ∀ t, φ (γ t) = φ (R (b+p*t))) (n : 𝓞 K) :
    φ (extendRight a b R (residual p b R γ) n) = φ (R n) := by
  simp only [extendRight,residual,map_mul,map_inv,hγ,inv_mul_cancel,mul_one]

omit [NumberField K] in
theorem extendRight_mem {W : Subgroup (𝓞 K → G)}
    (ha : ∀ f ∈ W, ∀ s t : 𝓞 K, (fun n => f (s+t*n)) ∈ W)
    (hR : R ∈ W) (hγ : γ ∈ W) : extendRight a b R (residual p b R γ) ∈ W := by
  have ht : residual p b R γ ∈ W := W.mul_mem (W.inv_mem (ha R hR b p)) hγ
  have h : (fun n => residual p b R γ (a*(n-b))) ∈ W := by
    simpa only [sub_eq_neg_add,mul_add] using
      ha _ ht (a*(-b)) a
  exact W.mul_mem hR h

end Lifting
end SarnakK.PrimeTransfer.MarkWave
