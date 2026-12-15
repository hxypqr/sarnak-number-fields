module

public import SarnakK.ColourMatrix
public import SarnakK.TwoLabels

/-!
# Reduction of integral matrix entries modulo rational integers

Each entry may use its own finite family of additive coordinates on
the lattice. The coefficients of the coordinate polynomials are integral,
so congruence modulo b in the lattice descends to congruence modulo b
in each matrix entry, without a denominator or a coprimality condition.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ColourMatrix
open scoped NumberField

variable {K : Type} [Field K] {ι : Type*}

def PolynomialEntry (g : 𝓞 K → ℤ) : Prop :=
  ∃ σ : Type, Finite σ ∧ ∃ f : σ → 𝓞 K →+ ℤ, ∃ P : MvPolynomial σ ℤ,
    ∀ x, g x = MvPolynomial.eval (fun i => f i x) P

def PolynomialEntries (A : 𝓞 K → Matrix ι ι ℤ) : Prop :=
  ∀ i j, PolynomialEntry (fun x => A x i j)

variable {A : 𝓞 K → Matrix ι ι ℤ}

theorem polynomial_entries_of_eval {σ : Type} [Finite σ] (f : σ → 𝓞 K →+ ℤ)
    (P : ι → ι → MvPolynomial σ ℤ)
    (h : ∀ x i j, A x i j = MvPolynomial.eval (fun k => f k x) (P i j)) :
    PolynomialEntries A :=
  fun i j => ⟨σ,inferInstance,f,P i j,fun x => h x i j⟩

/-- In degree one, multiplication in a lattice basis has additive entries. -/
theorem polynomial_entries_mul_basis (B : Module.Basis ι ℤ (𝓞 K))
    (h : ∀ x i j, A x i j = B.repr (x * B j) i) : PolynomialEntries A := by
  intro i j
  let f : 𝓞 K →+ ℤ := {
    toFun := fun x => B.repr (x * B j) i
    map_zero' := by simp
    map_add' := by intro x y; simp [add_mul] }
  refine ⟨Unit,inferInstance,fun _ => f,MvPolynomial.X (),fun x => ?_⟩
  rw [MvPolynomial.eval_X]
  exact h x i j

theorem additive_coordinate_dvd (f : 𝓞 K →+ ℤ) (b : ℤ) (p q : 𝓞 K)
    (hpq : (b : 𝓞 K) ∣ p - q) : b ∣ f p - f q := by
  obtain ⟨u,hu⟩ := hpq
  refine ⟨f u,?_⟩
  rw [← map_sub, hu, ← zsmul_eq_mul, map_zsmul] <;> simp [zsmul_eq_mul]

theorem polynomial_entry_congruent {g : 𝓞 K → ℤ} (hg : PolynomialEntry g)
    (b : ℤ) (p q : 𝓞 K) (hpq : (b : 𝓞 K) ∣ p - q) : b ∣ g p - g q := by
  obtain ⟨σ,_,f,P,hP⟩ := hg
  rw [hP p,hP q]
  exact label_eval_congruent P (fun i => additive_coordinate_dvd (f i) b p q hpq)

theorem polynomial_entries_int_congruent (h : PolynomialEntries A)
    (b : ℤ) (p q : 𝓞 K) (hpq : (b : 𝓞 K) ∣ p - q) :
    ∀ i j, b ∣ A p i j - A q i j :=
  fun i j => polynomial_entry_congruent (h i j) b p q hpq

theorem polynomial_entries_congruent (h : PolynomialEntries A)
    (b : ℕ) (p q : 𝓞 K) (hpq : (b : 𝓞 K) ∣ p - q) :
    ∀ i j, (b : ℤ) ∣ A p i j - A q i j :=
  polynomial_entries_int_congruent h (b : ℤ) p q (by simpa only [Int.cast_natCast] using hpq)

end SarnakK.ColourMatrix
