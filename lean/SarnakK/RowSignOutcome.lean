module

public import SarnakK.RowSignMass
public import SarnakK.RowSignCorrected

/-!
# Quantitative form of the two alternatives in simultaneous lifting
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Overlap
open ColourMatrix (column applyReal IntegralOver)
variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {e : Coordinates K} {d r n : ℕ}

variable {A : Stage e r} {W : EdgeBook e r I P}
    {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    {T E : ℝ} {k : ℕ}


def Outcome (A : Stage e r) (W : EdgeBook e r I P) (G : Arcs I P)
    (S : Finset (𝓞 K)) (z : 𝓞 K → PolyR) (H T Y D : ℝ) (M : ℕ) : Prop :=
  HorizontalCase A S ⌊Y/(M:ℝ)⌋₊ M M ∨
  ∃ F ⊆ G, Symmetric F ∧ ∃ X ⊆ S, Y ≤ M*X.card ∧
    Y*(P.card:ℝ)^2 ≤ M*F.card ∧ (∀ a ∈ F, a.1.1.val ∈ X ∧ a.2.1.val ∈ X) ∧
    ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ ∃ R : 𝓞 K → PolyR,
      (∀ x, (R x).totalDegree ≤ A.d ∧ (R x).coeff 0 = 0) ∧
      (∀ x ∈ X, ∃ p : Poly, p.totalDegree ≤ A.d ∧ p.coeff 0 = 0 ∧ C (m:ℝ)*R x = realPoly p) ∧
      (∀ x ∈ X, ∀ a : J →₀ ℕ, a ≠ 0 → |(z x - R x).coeff a| ≤ D) ∧
      Model (A.reduce R) X (z-R) H ∧ LocalBook W.constantRight (A.reduce R) F T

theorem HorizontalCase.raise {M M' : ℝ} {m : ℕ} (h : HorizontalCase A S m M M)
    (hm : M ≤ M') : HorizontalCase A S m M' M' := by
  obtain ⟨w,hw,hb,X,hX,hc,h⟩ := h
  refine ⟨w,hw,fun i => (hb i).trans hm,X,hX,hc,?_⟩
  intro x hx
  obtain ⟨p,hp,hp'⟩ := h _ hx
  exact ⟨p,hp,fun t ht => (hp' t ht).trans hm⟩

set_option maxHeartbeats 1500000 in
theorem Lifted.outcome {M Y α C₀ H : ℝ} {D₀ l j : ℕ} (hD : 1 ≤ D₀)
    (ha : 0 < α) (hc : 0 < C₀) (hy : 0 < Y) (hcap : 128*C₀/α ≤ D₀)
    (ht : 0 < t) (ht' : t ≤ 2) (hl : 1 ≤ t*(D₀:ℝ)^l)
    (hm₁ : 1+2*l ≤ j) (hm₂ : (1+(l+1)*2)*A.d ≤ j)
    (h : Lifted W G S t (8*C₀/(α*Y)/t) M z A.d (D₀^(1+(l+1)*2)))
    (hS : S ⊆ I) (hM : 0 ≤ M) (model : Model A I z H) (book : LocalBook W A G T) :
    Outcome A W G S z H T Y M (D₀^j) := by
  obtain ⟨F,hF,fs,X,hX,hv,he,hf,m,hm,hm',R,hr⟩ := h.unpack hS hM model book
  have hvol := volume_quotient hy ha hc ht (Nat.cast_nonneg _) hcap hl hv
  have hD' : 1 ≤ (D₀:ℝ) := by exact_mod_cast hD
  obtain ⟨h₁,h₂⟩ := volume_result hy ht ht' (Nat.cast_nonneg _) hD' hvol he j hm₁
  rw [← Nat.cast_pow D₀ j] at h₁ h₂
  rw [← pow_mul] at hm'
  exact Or.inr ⟨F,hF,fs,X,hX,h₁,h₂,hf,m,hm,hm'.trans (Nat.pow_le_pow_right hD hm₂),R,hr⟩

theorem Outcome.scalar {A : Stage e 0} {W : EdgeBook e 0 I P}
    {H T Y D : ℝ} {M : ℕ} (h : Outcome A W G S z H T Y D M) :
    ∃ F ⊆ G, Symmetric F ∧ ∃ X ⊆ S, Y ≤ M*X.card ∧
      Y*(P.card:ℝ)^2 ≤ M*F.card ∧ (∀ a ∈ F, a.1.1.val ∈ X ∧ a.2.1.val ∈ X) ∧
      ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ ∃ R : 𝓞 K → PolyR,
        (∀ x, (R x).totalDegree ≤ A.d ∧ (R x).coeff 0 = 0) ∧
        (∀ x ∈ X, ∃ p : Poly, p.totalDegree ≤ A.d ∧ p.coeff 0 = 0 ∧ C (m:ℝ)*R x = realPoly p) ∧
        (∀ x ∈ X, ∀ a : J →₀ ℕ, a ≠ 0 → |(z x - R x).coeff a| ≤ D) ∧
        Model (A.reduce R) X (z-R) H ∧ LocalBook W.constantRight (A.reduce R) F T := by
  rcases h with ⟨w,hw,_⟩ | h
  · exact (hw (Subsingleton.elim _ _)).elim
  exact h

end SarnakK.SimLift
