module

public import SarnakK.DetectKLog

/-!
# Transfer of the signal to the ordered generator chart

Use the same vertical frequency and observable. Both Lipschitz
bounds can increase by the cost of comparing the charts.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke Lifting Interpolation AddCircle OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M N P r L b : ℕ}

structure AdaptedSignal {X : PolynomialSpace e} {s M : ℕ}
    (A : X.CentralData s M) (hg : X.ExactGrid)
    (L P : ℕ) (g : 𝓞 K → X.G) (F : X.G ⧸ X.lattice → ℂ) (m : ℤ) : Prop where
  polynomial : A.GroupPolynomial g
  initial : g 0 = 1
  nonzero : m ≠ 0
  frequency : ∀ t u : ℝ, ‖m • ((t-u:ℝ) : AddCircle (1:ℝ))‖ ≤
    (P:ℝ) * A.secondQuotient hg (A.Z.z t) (A.Z.z u)
  unit : ∀ x, ‖F x‖ ≤ 1
  character : ∀ (t : ℝ) (x : X.G),
    F (A.Z.z t*x) = fourier m (t : AddCircle (1:ℝ)) * F x
  lip : ∀ x y, ‖F x - F y‖ ≤ P * A.secondQuotient hg x y
  mean : (P:ℝ)⁻¹ ≤ ‖cubeMean e L (fun x : X.G => F x) g‖

theorem IntrinsicSignal.adapted {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {F : X.G ⧸ X.lattice → ℂ} {m : ℤ}
    (h : IntrinsicSignal A L N g F m) (hg : X.ExactGrid) (hr : Fintype.card X.I ≤ r)
    (hm : 2 ≤ M) (hn : M ≤ N) (hp : N * M^chartPrice s r ≤ P) :
    AdaptedSignal A hg L P g F m := by
  have hM : 0 < M := by omega
  have hN : 0 < (N:ℝ) := by exact_mod_cast hM.trans_le hn
  have hP := (Nat.le_mul_of_pos_right _ (pow_pos hM _)).trans hp
  have hh (x y : X.G ⧸ X.lattice) :
      (N:ℝ) * X.cosetLength x y ≤ P * A.secondQuotient hg x y := by
    refine (mul_le_mul_of_nonneg_left (A.quotient_compare hg hr hm x y) hN.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (A.second_nonneg hg _ _)
  exact ⟨h.polynomial,h.initial,h.nonzero,fun t u => (h.frequency t u).trans (hh _ _),
    h.unit,h.character,fun x y => (h.lip x y).trans (hh x y),
    (inv_anti₀ hN (Nat.cast_le.mpr hP)).trans h.mean⟩

namespace CentralData

variable (A : X.CentralData s M)

include A in
theorem first_plane (hg : X.ExactGrid) (hr : Fintype.card X.I ≤ r)
    (hm : 2 ≤ M) (hn : M ≤ N)
    {H : Subgroup X.G} (h : PlaneHeight (N^b) (Set.range fun x : ↥H => A.firstKind x.val)) :
    PlaneHeight (N^planePrice s r b) (Set.range fun x : ↥H => X.lieCoord s x.val) := by
  have hN : 0 < N := by omega
  obtain ⟨V,⟨S,hV,hS⟩,he⟩ := A.first_height h
  refine ⟨X.columns s '' S,?_,?_⟩
  · rw [he,hV,← Submodule.map_span]
    rfl
  rintro _ ⟨v,hv,rfl⟩ i
  have h' (j : X.I) : SmallRat (N^b) (v j) := by
    obtain ⟨q,hnum,hden,hq⟩ := hS v hv j
    rw [hq]
    exact SmallRat.cast hnum hden
  rw [columns_apply]
  apply SmallRat.rational
  refine (SmallRat.sum Finset.univ (fun j =>
    (h' j).mul ((A.column_rat hg hr hm i j).mono (Nat.pow_le_pow_left hn _)))).mono ?_
  rw [Finset.card_univ,planePrice,pow_mul,pow_add,pow_add,pow_one,mul_assoc]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (hm.trans hn)) _).trans
    (Nat.pow_le_pow_right (by positivity) hr)

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
