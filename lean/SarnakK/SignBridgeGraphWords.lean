module

public import SarnakK.RaisingBridgeNilFamily
public import SarnakK.HeckeBridgeCutCover

/-!
# The affine dictionary on one common rational presentation
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev ColourMatrix

def periodic (K : Type) [Field K] (D : ℕ) : Set (𝓞 K → ℂ) :=
  {ψ | (∀ n, ‖ψ n‖ ≤ 1) ∧ ∃ d : ℕ, 0 < d ∧ d ≤ D ∧
    ∀ x y, reduceLabel K d x = reduceLabel K d y → ψ x = ψ y}

def modelWords (e : Coordinates K) (p : Presentation) (s D : ℕ) : Set (𝓞 K → ℂ) :=
  {f | ∃ ψ ∈ periodic K D, ∃ (F : Space p.dim → ℂ) (g : 𝓞 K → Space p.dim),
    p.chart.Observable p.L F ∧ LatticeTrajectory e s g ∧
    f = fun n => ψ n * F (g n)}

variable {e : Coordinates K} {p : Presentation} {s D : ℕ}

theorem model_unit : ∀ f ∈ modelWords e p s D, ∀ n, ‖f n‖ ≤ 1 := by
  rintro _ ⟨ψ,hψ,F,g,hF,hg,rfl⟩ n
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hψ.1 n)).trans (hF.unit _)

theorem model_affine : AffineStable (modelWords e p s D) := by
  rintro q a f ⟨ψ,⟨hu,d,hd,hle,hψ⟩,F,g,hF,hg,rfl⟩
  refine ⟨fun n => -ψ (a+q*n),⟨fun n => by rw [norm_neg]; exact hu _,d,hd,hle,?_⟩,
    F,_,hF,hg.affine (AddMonoidHom.mulLeft q) a,?_⟩
  · intro x y hxy
    exact congrArg Neg.neg (hψ _ _ (by rw [map_add,map_add,map_mul,map_mul,hxy]))
  · funext n
    change -(ψ (a+q*n)*F (g (a+q*n))) = -ψ (a+q*n)*F (g (a+q*n))
    rw [neg_mul]

theorem model_contains {ι : Type} {ψ : ι → 𝓞 K → ℂ} (hψ : WindowPeriod ψ D)
    {F : ι → Space p.dim → ℂ} (hf : ∀ j, p.chart.Observable p.L (F j))
    {g : ι → 𝓞 K → Space p.dim} (hg : ∀ j, LatticeTrajectory e s (g j)) :
    ∀ j, (fun n => ψ j n * (F j ∘ g j) n) ∈ modelWords e p s D :=
  fun j => ⟨_,hψ j,_,_,hf j,hg j,rfl⟩

end SarnakK.PrimeTransfer.MarkGraph
