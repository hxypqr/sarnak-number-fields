module

public import SarnakK.MarkWaveLieDetection

/-!
# Coordinate form of the central factorization problem

The target is the one-dimensional central character estimate of
Leng, Sah and Sawhney, arXiv 2402.17994v3, Theorem 5.4. The time
dimension and filtration degree are fixed. The correlation threshold
is 1/M. The size loss is a power of M at fixed dimension.

These definitions use polynomial coordinates and a commensurate grid.
Relating them to the paper's adapted Mal'cev metric and lattice is a
separate step. The estimate is a proposition, with no assumed proof.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Vertical AddCircle
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}

namespace PolynomialSpace

structure CentralData (X : PolynomialSpace e) (s M : ℕ) where
  positive : ∀ i, 0 < X.degree i
  bound : ∀ i, X.degree i ≤ s
  law : CoordinateLaws s M X.coord
  lattice : ∃ m ≤ M, 0 < m ∧ LatticeBound X.coord X.lattice m
  Z : CentralLine X.lattice
  j : X.I
  axis : ∀ t i, X.coord (Z.z t) i = if i = j then t else 0

structure CentralSignal {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)
    (L : ℕ) (g : 𝓞 K → X.G) (ψ : X.G → ℂ) (m : ℤ) : Prop where
  path : g ∈ X.paths
  initial : g 0 = 1
  nonzero : m ≠ 0
  height : |m| ≤ (M:ℤ)
  unit : ∀ x, ‖ψ x‖ ≤ 1
  lattice : ∀ x z, z ∈ X.lattice → ψ (x*z) = ψ x
  character : ∀ (t : ℝ) x, ψ (A.Z.z t*x) = fourier m (t : AddCircle (1:ℝ)) * ψ x
  lip : ∀ x y, ‖ψ x - ψ y‖ ≤ M * ‖X.coord (x*y⁻¹)‖
  mean : (M:ℝ)⁻¹ ≤ ‖cubeMean e L ψ g‖

def smoothSteps (X : PolynomialSpace e) (L B : ℕ) (ε : 𝓞 K → X.G) : Prop :=
  ∀ t, PositiveBox e L t → ∀ j, PositiveBox e L (t+timeBasis e j) →
    ‖X.coord (ε (t+timeBasis e j)*(ε t)⁻¹)‖ ≤ (B:ℝ)/L

def lieCoord (X : PolynomialSpace e) (s : ℕ) (x : X.G) (i : X.I) :=
  blend s 1 (fun n => X.coord (x^n) i)

def factors {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)
    (L B : ℕ) (g : 𝓞 K → X.G) : Prop :=
  ∃ H : Subgroup X.G, (∀ t, A.Z.z t ∈ H → t = 0) ∧
    PlaneHeight B (Set.range fun x : ↥H => X.lieCoord s x.val) ∧
    ∃ ε ∈ X.paths, ∃ f ∈ X.paths, ∃ γ ∈ X.paths,
      ε 0 = 1 ∧ f 0 = 1 ∧ γ 0 = 1 ∧ X.smoothSteps L B ε ∧
      PositiveRational e X.coord B γ ∧ (∀ t, f t ∈ H) ∧
      ∀ t, g t = ε t * f t * γ t

end PolynomialSpace

def CentralEstimate (e : Coordinates K) (s : ℕ) : Prop :=
  ∃ D : ℕ → ℕ, (∀ u : ℕ → ℕ, TowerBound u → TowerBound (fun n => D (u n))) ∧
    (∀ r, 0 < D r) ∧ ∀ r M L, 11 ≤ M → M^(D r) ≤ L →
    ∀ {X : PolynomialSpace e} (A : X.CentralData s M), Fintype.card X.I ≤ r →
    ∀ g ψ m, PolynomialSpace.CentralSignal A L g ψ m →
      PolynomialSpace.factors A L (M^(D r)) g

end SarnakK.PrimeTransfer.MarkWave
