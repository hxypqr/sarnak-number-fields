module

public import SarnakK.MixedKKaiPairing
public import SarnakK.KaiKNilBound

/-!
# The only nilsequence tests needed to estimate the prime error

Each test is a one-variable polynomial nilsequence evaluated on one
explicit affine integer form. The normalization leaves room for both
the supremum and the Lipschitz constant.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke Hecke.CoordinateInverse
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


variable {s c r M N : ℕ} {T : Lie.Series}

def Normalized (A : Lie.Model T r s M) (F : A.G ⧸ A.lattice → ℂ) : Prop :=
  (∀ x, ‖F x‖ ≤ 1/2) ∧ (∀ x y, ‖F x - F y‖ ≤ A.quotientLength x y / 2)

theorem normalize {A : Lie.Model T r s M} (hM : 0 < M)
    {F : A.G ⧸ A.lattice → ℂ} (hf : A.Observable F) :
    Normalized A (fun x => F x / ((2*(M:ℝ):ℝ):ℂ)) := by
  constructor
  · intro x
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
      div_le_iff₀ (by positivity)]
    exact (hf.bound x).trans_eq (by ring)
  intro x y
  rw [← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    div_le_iff₀ (by positivity)]
  exact (hf.lip x y).trans_eq (by ring)

def wave (e : Coordinates K) (N : ℕ) (A : Lie.Model T r s M)
    (F : A.G ⧸ A.lattice → ℂ) (g : ℤ → A.G) (x : 𝓞 K) :=
  F (g (flattenTime e N x))

def level (N : ℕ) (ρ : ℝ) := Real.log (N:ℝ)^ρ

def NilBound (e : Coordinates K) (N s : ℕ) (T : Lie.Series) (ρ : ℝ) : Prop :=
  ∀ r M : ℕ, (r:ℝ) ≤ level N ρ → (M:ℝ) ≤ Real.exp (level N ρ) →
    ∀ (A : Lie.Model T r s M) (F : A.G ⧸ A.lattice → ℂ), Normalized A F →
    ∀ g : ℤ → A.G, A.PolynomialOrbit g →
      ‖𝔼 x ∈ centredBox e N, (remainder N x:ℂ)*wave e N A F g x‖ ≤
        Real.exp (-(level N ρ))

/-- A complete-box prime correlation estimate, in the no-exceptional-zero case.
This is the restricted analytic task suggested by Kai, §9. -/
def PrimeNil (e : Coordinates K) : Prop :=
  ∀ s : ℕ, 0 < s → ∀ T : Lie.Series, ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
    ∀ᶠ N : ℕ in atTop,
      ¬ ExceptionalZero K ((cutoff N:ℝ)+1) C → NilBound e N s T ρ

theorem NilBound.transfer {e : Coordinates K} {ρ : ℝ} (h : NilBound e N s T ρ)
    (hr : (r:ℝ) ≤ level N ρ) (hM : 0 < M) (hsize : 2*(M:ℝ)^2 < Real.exp (level N ρ))
    (A : Lie.Model T r s M) (F : A.G ⧸ A.lattice → ℂ) (hf : A.Observable F)
    (g : ℤ → A.G) (hg : A.PolynomialOrbit g) :
    ‖𝔼 x ∈ centredBox e N, (remainder N x:ℂ)*wave e N A F g x‖ < (M:ℝ)⁻¹ := by
  have h₀ : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have h₁ : (M:ℝ) ≤ Real.exp (level N ρ) := (show (M:ℝ) ≤ 2*(M:ℝ)^2 by nlinarith).trans hsize.le
  have ht := h r M hr h₁ A _ (normalize hM hf) g hg
  simp only [wave,← mul_div_assoc,← Finset.expect_div,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*(M:ℝ)),Real.exp_neg] at ht
  refine ((div_le_iff₀ (by positivity)).mp ht).trans_lt ?_
  rw [← div_eq_inv_mul,← one_div,div_lt_div_iff₀ (Real.exp_pos _) (by positivity),one_mul]
  exact lt_of_eq_of_lt (by ring) hsize

theorem NilBound.no_correlation {e : Coordinates K} {ρ δ J : ℝ}
    (h : NilBound e N s T ρ) (hJ : 1 ≤ J)
    (hdim : Lie.cutoff δ ^ c ≤ level N ρ)
    (hsize : 2*(Lie.cap c δ:ℝ)^2 < Real.exp (level N ρ)) :
    ¬ Lie.Correlation T s c (codeLength K (extent N)) δ
      (fun n => (coded e N J (remainder N) n:ℂ)) := by
  rintro ⟨r,hr,A,F,hf,g,hg,hc⟩
  have hu := h.transfer (hr.trans hdim) (Lie.cap_pos c δ) hsize A F hf g hg
  exact hu.not_ge (hc.trans (coded_correlation e N hJ (remainder N) (fun n => F (g n))))

end SarnakK.PrimeClasses.Kai
