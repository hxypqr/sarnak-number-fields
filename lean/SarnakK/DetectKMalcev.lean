module

public import SarnakK.DetectKBasis

/-!
# Graph detection from the central factorization in Mal'cev coordinates

The remaining estimate is the polynomial-group instance of Theorem 5.4
of Leng, Sah and Sawhney (arXiv:2402.17994v3), with the correlation
threshold set to the reciprocal of the complexity parameter. A fixed
power in that theorem is absorbed into the dimension-dependent exponent.
No factorization theorem is asserted here without a hypothesis.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting PolynomialSpace AddCircle
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M N P r L : ℕ}

namespace PolynomialSpace

structure MalcevSignal {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)
    (hg : X.ExactGrid) (L P : ℕ) (g : 𝓞 K → X.G) (F : X.G ⧸ X.lattice → ℂ)
    (m : ℤ) : Prop where
  polynomial : A.GroupPolynomial g
  initial : g 0 = 1
  nonzero : m ≠ 0
  frequency : ∀ t u : ℝ, ‖m • ((t-u:ℝ) : AddCircle (1:ℝ))‖ ≤
    (P:ℝ) * A.secondQuotient hg (A.Z.z t) (A.Z.z u)
  character : ∀ (t : ℝ) (x : X.G),
    F (A.Z.z t*x) = fourier m (t : AddCircle (1:ℝ)) * F x
  lip : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ P ∧
    (∀ x, ‖F x‖ ≤ a) ∧ ∀ x y, ‖F x - F y‖ ≤ b * A.secondQuotient hg x y
  mean : (P:ℝ)⁻¹ ≤ ‖cubeMean e L (fun x : X.G => F x) g‖

theorem AdaptedSignal.malcev {A : X.CentralData s M} {hg : X.ExactGrid}
    {g : 𝓞 K → X.G} {F : X.G ⧸ X.lattice → ℂ} {m : ℤ}
    (h : AdaptedSignal A hg L N g F m) (hn : 0 < N) (hp : 1+N ≤ P) :
    MalcevSignal A hg L P g F m := by
  have hh : (N:ℝ) ≤ P := by exact_mod_cast (show N ≤ P by omega)
  refine ⟨h.polynomial,h.initial,h.nonzero,?_,h.character,
    ⟨1,N,zero_le_one,Nat.cast_nonneg _,by exact_mod_cast hp,h.unit,h.lip⟩,
    (inv_anti₀ (by positivity) hh).trans h.mean⟩
  exact fun t u => (h.frequency t u).trans (mul_le_mul_of_nonneg_right hh
    (A.second_nonneg hg _ _))

end PolynomialSpace

def MalcevCentralEstimate (e : Coordinates K) (s : ℕ) : Prop :=
  ∃ D : ℕ → ℕ, (∀ u : ℕ → ℕ, TowerBound u → TowerBound (fun n => D (u n))) ∧
    (∀ r, 0 < D r) ∧ ∀ r P L, 11 ≤ P → P^(D r) ≤ L →
    ∀ {X : PolynomialSpace e} {M : ℕ} (A : X.CentralData s M) (hg : X.ExactGrid),
    Fintype.card X.I ≤ r → MalcevBasis A hg P →
    ∀ g F m, MalcevSignal A hg L P g F m → adaptedFactors A hg L (P^(D r)) g

theorem MalcevCentralEstimate.adapted (h : MalcevCentralEstimate e s) :
    AdaptedCentralEstimate e s := by
  obtain ⟨D,hD,hd,h⟩ := h
  refine ⟨fun r => (2+bracketPrice s r)*D r,fun u hu =>
    ((TowerBound.const 2).add (bracketPrice_tower hu)).mul (hD u hu),
    fun r => Nat.mul_pos (by omega) (hd _),?_⟩
  intro r M N L hm hn hl X A hg hr _ _ _ g F m he
  let P := N^(2+bracketPrice s r)
  have hN : 0 < N := by omega
  have hp : 1+N ≤ P := by
    have hh : 1+N ≤ N^2 := by nlinarith
    exact hh.trans (Nat.pow_le_pow_right hN (Nat.le_add_right _ _))
  have hb : M^bracketPrice s r ≤ P :=
    (Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right hN (Nat.le_add_left _ _))
  rw [pow_mul] at hl ⊢
  exact h r P L (by omega) hl A hg hr (A.basis hg hr (by omega) hb)
    g F m (he.malcev hN hp)

theorem MalcevCentralEstimate.graphs (h : MalcevCentralEstimate e s) :
    Lifting.Bundle.Flag.GraphDetection e s :=
  h.adapted.graphs

end SarnakK.PrimeTransfer.MarkWave
