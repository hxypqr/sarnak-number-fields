module

public import SarnakK.PrimeFibre

/-!
# Integral homogeneous forms on the lattice

Use all integral additive coordinates as linear generators. This is the
integer polynomial lattice, with products of linear coordinates and no
division by factorials. The degree is tracked even when a form vanishes.
A level M means a pullback by multiplication by M, including when the
new label and M have common prime factors.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Forms

variable {R : Type} [CommRing R]

def Homogeneous (d : ℕ) (f : R → ℝ) : Prop :=
  ∀ (n : ℕ) (x : R), f (n * x) = (n : ℝ) ^ d * f x

inductive Integral : ℕ → (R → ℝ) → Prop where
  | const (c : ℤ) : Integral 0 (fun _ => (c : ℝ))
  | linear (u : R →+ ℤ) : Integral 1 (fun x => (u x : ℝ))
  | plus {d : ℕ} {f g : R → ℝ} : Integral d f → Integral d g →
      Integral d (fun x => f x + g x)
  | times {d e : ℕ} {f g : R → ℝ} : Integral d f → Integral e g →
      Integral (d + e) (fun x => f x * g x)

variable {d e : ℕ} {f g : R → ℝ}

theorem homogeneous_of_integral (h : Integral d f) : Homogeneous d f := by
  induction h with
  | const c => intro n x; simp
  | linear u =>
    intro n x
    dsimp only
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, pow_one]
  | plus _ _ ih ig =>
    intro n x
    simp only [ih n x, ig n x, mul_add]
  | times _ _ ih ig =>
    intro n x
    simp only [ih n x, ig n x, pow_add]
    ring

theorem integral_values (h : Integral d f) (x : R) : ∃ z : ℤ, f x = (z : ℝ) := by
  induction h with
  | const c => exact ⟨c,rfl⟩
  | linear u => exact ⟨u x,rfl⟩
  | plus _ _ ih ig =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := ig
    exact ⟨u+v, by simp only [Int.cast_add, hu, hv]⟩
  | times _ _ ih ig =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := ig
    exact ⟨u*v, by simp only [Int.cast_mul, hu, hv]⟩

theorem substitute (a : R) (h : Integral d f) : Integral d (fun x => f (a * x)) := by
  induction h with
  | const c => exact .const c
  | linear u =>
    let v : R →+ ℤ := {
      toFun := fun x => u (a * x)
      map_zero' := by simp
      map_add' := by intro x y; rw [mul_add, map_add] }
    exact .linear v
  | plus _ _ ih ig => exact .plus ih ig
  | times _ _ ih ig => exact .times ih ig

theorem combine (c : ℤ) (h : Integral d f) : Integral d (fun x => (c : ℝ) * f x) := by
  simpa only [zero_add] using (Integral.times (Integral.const c) h)

/-- At level M a single multiplication acts on the full form. -/
def Level (d : ℕ) (M : R) (f : R → ℝ) : Prop :=
  ∃ p : R → ℝ, Integral d p ∧ ∀ x, f x = p (M * x)

variable {M : R}

theorem level_one : Level d 1 f ↔ Integral d f := by
  constructor
  · rintro ⟨p,hp,he⟩
    have h : f = p := funext fun x => by simpa only [one_mul] using he x
    exact h.symm ▸ hp
  · exact fun h => ⟨f,h,fun x => by rw [one_mul]⟩

theorem level_integral (hf : Level d M f) : Integral d f := by
  obtain ⟨p,hp,he⟩ := hf
  rw [show f = fun x => p (M * x) from funext he]
  exact substitute M hp

theorem level_substitute (a : R) (hf : Level d M f) : Level d M (fun x => f (a * x)) := by
  obtain ⟨p,hp,he⟩ := hf
  refine ⟨_,substitute a hp,fun x => ?_⟩
  dsimp only
  rw [he, mul_left_comm M a]

theorem raise_level (a : R) (hf : Level d M f) : Level d (M * a) (fun x => f (a * x)) := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p,hp,fun x => by simp only [he, mul_assoc]⟩

theorem level_plus (hf : Level d M f) (hg : Level d M g) : Level d M (fun x => f x + g x) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,he'⟩ := hg
  exact ⟨_,.plus hp hq,fun x => by simp only [he,he']⟩

theorem level_scale (c : ℤ) (hf : Level d M f) : Level d M (fun x => (c : ℝ) * f x) := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨_,combine c hp,fun x => by simp only [he]⟩

theorem level_sub (hf : Level d M f) (hg : Level d M g) : Level d M (fun x => f x - g x) := by
  simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using
    level_plus hf (level_scale (-1) hg)

theorem level_congr (hf : Level d M f) (h : ∀ x, f x = g x) : Level d M g :=
  (funext h : f = g) ▸ hf

end SarnakK.Forms
