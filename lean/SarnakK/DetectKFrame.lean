module

public import SarnakK.DetectKParameter

/-!
# Rational filtered Lie groups in a global smooth chart
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Central
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace
open scoped Classical BigOperators commutatorElement Manifold ContDiff

variable {G I : Type} [Group G] [Fintype I]

/-- An ordered frame with first- and second-kind charts. No number
field or polynomial multiplication formulas are part of these data. -/
structure Frame (G I : Type) [Group G] [Fintype I] where
  Γ : Subgroup G
  layer : ℕ → Subgroup G
  axis : Subgroup G
  coord : G ≃ (I → ℝ)
  columns : (I → ℝ) ≃ₗ[ℝ] (I → ℝ)
  first : G ≃ (I → ℝ)
  second : (I → ℝ) ≃ G
  weight : I → ℕ
  order : I ≃ Fin (Fintype.card I)
  j : I

namespace Frame

variable (B : Frame G I)

def line (i : I) (t : ℝ) : G := B.first.symm (Pi.single i t)

def word (v : I → ℝ) : ℕ → G
  | 0 => 1
  | n+1 => if h : n < Fintype.card I then
      word v n * B.line (B.order.symm ⟨n,h⟩) (v (B.order.symm ⟨n,h⟩))
    else word v n

def gauge : Gauge G where
  size x := ‖B.second.symm x‖
  nonneg _ := norm_nonneg _

def quotient (u v : G ⧸ B.Γ) :=
  sInf {c | ∃ x y : G, (x : G ⧸ B.Γ) = u ∧ (y : G ⧸ B.Γ) = v ∧ B.gauge.travel x y = c}

def height (H : Subgroup G) (P : ℕ) :=
  PlaneHeight P (Set.range fun x : ↥H => B.first x.val)

def TangentBound (P : ℕ) :=
  ∀ i j : I, ∃ c : I → ℚ, (∀ k, (c k).num.natAbs ≤ P ∧ (c k).den ≤ P) ∧
    ∀ k, HasDerivAt (fun t => deriv (fun u => B.coord ⁅B.line i t,B.line j u⁆ k) 0)
      (B.columns (fun l => (c l:ℝ)) k) 0

variable [TopologicalSpace G] [ChartedSpace (I → ℝ) G]

/-- In this one global chart, the columns are the tangent vectors of
the exponential rays. Measuring the mixed derivative of the group
commutator in the column basis gives the structure constants. -/
structure Rational (B : Frame G I) (s P : ℕ) : Prop where
  coord_zero : B.coord 1 = 0
  coord_smooth : ContMDiff 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) ∞ B.coord
  coord_inv : ContMDiff 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) ∞ B.coord.symm
  exponential : ∀ (v : I → ℝ) (t u : ℝ),
    B.first.symm ((t+u) • v) = B.first.symm (t • v) * B.first.symm (u • v)
  velocity : ∀ (v : I → ℝ) (k : I),
    HasDerivAt (fun t : ℝ => B.coord (B.first.symm (t • v)) k) (B.columns v k) 0
  bracket : B.TangentBound P
  product : ∀ v, B.second v = B.word v (Fintype.card I)
  grid : ∀ v, B.second v ∈ B.Γ ↔ ∀ i, ∃ n : ℤ, v i = n
  discrete : DiscreteTopology ↥B.Γ
  compact : CompactSpace (G ⧸ B.Γ)
  ordered : ∀ i j, B.order i ≤ B.order j → B.weight i ≤ B.weight j
  grades : ∀ i, 1 ≤ B.weight i ∧ B.weight i ≤ s
  adapted : ∀ d x, x ∈ B.layer d ↔ ∀ i, B.weight i < d → B.first x i = 0
  layers : ∀ d, IsClosed (B.layer d : Set G) ∧ IsPathConnected (B.layer d : Set G)
  full : B.layer 0 = ⊤ ∧ B.layer 1 = ⊤
  trivial : B.layer (s+1) = ⊥
  descent : Antitone B.layer
  commutator : ∀ d e, ⁅B.layer d,B.layer e⁆ ≤ B.layer (d+e)
  nilpotent : (⊤ : Subgroup G).lowerCentralSeries s = ⊥
  marked : (B.axis : Set G) = Set.range (B.line B.j)
  central : B.axis ≤ Subgroup.center G
  primitive : ∀ t, B.line B.j t ∈ B.Γ ↔ ∃ n : ℤ, t = n
  rational : B.height B.axis P

end Frame
end SarnakK.PrimeTransfer.MarkWave.Central
