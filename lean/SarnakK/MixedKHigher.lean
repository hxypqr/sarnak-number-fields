module

public import SarnakK.MixedKLinear
public import SarnakK.MixedKJet

/-!
# High derivatives after the horizontal correction

By alternation the correction to the central phase is a sum of
products of linear forms and scalar horizontal coordinates. Thus only
two consecutive orders of derivatives of the latter are needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.MixedCentral
open scoped BigOperators Classical
open SimLift TwoStep ColourMatrix

variable {ι : Type} [Fintype ι] {r : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "D" => (ι → ℝ)
local notation "G" => ((Fin r → ℝ) × ℝ)


open Flatten
open scoped ContDiff

def component (L : SkewLaw r) (W : Fin r → D) (j : Fin r) : D →L[ℝ] ℝ :=
  ((L.B.flip (Pi.basisFun ℝ (Fin r) j)).comp (action W)).toContinuousLinearMap

def size (L : SkewLaw r) (W : Fin r → D) := L.scale * ((Fintype.card ι:ℝ) * ‖W‖)

theorem size_nonneg (L : SkewLaw r) (W : Fin r → D) : 0 ≤ size L W :=
  mul_nonneg L.pos (by positivity)

theorem action_norm (W : Fin r → D) (u : D) :
    ‖action W u‖ ≤ (Fintype.card ι:ℝ)*‖W‖*‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Real.norm_eq_abs,mul_assoc]
  apply sum_bound
  intro i
  rw [abs_mul]
  have h₁ := (norm_le_pi_norm (W j) i).trans (norm_le_pi_norm W j)
  have h₂ := norm_le_pi_norm u i
  rw [Real.norm_eq_abs] at h₁ h₂
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (norm_nonneg _)

theorem component_norm (L : SkewLaw r) (W : Fin r → D) (j : Fin r) (u : D) :
    |component L W j u| ≤ size L W*‖u‖ := by
  refine (L.bound (action W u) (Pi.basisFun ℝ (Fin r) j)).trans ?_
  rw [Pi.basisFun_apply,Pi.norm_single,norm_one,mul_one,size,mul_assoc]
  exact mul_le_mul_of_nonneg_left (action_norm W u) L.pos

theorem corrected_eq (L : SkewLaw r) (W : Fin r → D) (g : D → G) :
    corrected L W g = fun u => (g u).2 + ∑ j, component L W j u * (g u).1 j := by
  funext u
  change (0:ℝ) + (g u).2 + L.B (action W u - (g u).1) (g u).1 = _
  rw [zero_add,map_sub,LinearMap.sub_apply,L.alt,sub_zero,
    ← coordinates_pair (L.B (action W u)) (g u).1]
  rfl

variable {L : SkewLaw r} {W : Fin r → ι → ℝ}
  {g : (ι → ℝ) → (Fin r → ℝ) × ℝ} {n l : ℕ} {M T : ℝ} {x : ι → ℝ}

def jetSize (L : SkewLaw r) (W : Fin r → D) (n : ℕ) (M : ℝ) :=
  M + (r:ℝ) * (((n:ℝ)+2)*(size L W*M))

theorem ordered_corrected (hg : ContDiff ℝ ∞ g) (hx : ‖x‖ ≤ T)
    (hz : ∀ α, |ordered (fun u => (g u).2) (n+1) α x| ≤ M)
    (hh : ∀ j β, |ordered (fun u => (g u).1 j) n β x| ≤ M)
    (ht : ∀ j γ, T*|ordered (fun u => (g u).1 j) (n+1) γ x| ≤ M)
    (α : Fin (n+1) → ι) : |ordered (corrected L W g) (n+1) α x| ≤ jetSize L W n M := by
  have hs (j : Fin r) : ContDiff ℝ ∞ (fun u => (g u).1 j) :=
    (contDiff_apply ℝ (fun _ => ℝ) j).comp hg.fst
  have hc (j : Fin r) : ContDiff ℝ ∞ (fun u => component L W j u * (g u).1 j) :=
    (component L W j).contDiff.mul (hs j)
  rw [corrected_eq,ordered_add hg.snd (ContDiff.sum fun j _ => hc j),ordered_sum hc]
  refine (abs_add_le _ _).trans (add_le_add (hz α) ?_)
  conv_rhs => arg 1; rw [← Fintype.card_fin r]
  apply sum_bound
  intro j
  exact ordered_mul_linear (hs j) (size_nonneg L W) (component_norm L W j)
    hx (hh j) (ht j) α

theorem hessian_corrected (hg : ContDiff ℝ ∞ g)
    (hz : ∀ α x, ‖x‖ ≤ T → |ordered (fun u => (g u).2) (l+3) α x| ≤ M)
    (hh : ∀ j β x, ‖x‖ ≤ T → |ordered (fun u => (g u).1 j) (l+2) β x| ≤ M)
    (ht : ∀ j γ x, ‖x‖ ≤ T → T*|ordered (fun u => (g u).1 j) (l+3) γ x| ≤ M) :
    Level (hessianJet (corrected L W g)) (l+1) T (jetSize L W (l+2) M) := by
  intro i α x hx
  obtain ⟨β,hβ⟩ := gradient_as_ordered (axisDiff i.2 (corrected L W g)) i.1 (l+1) α
  obtain ⟨γ,hγ⟩ := gradient_as_ordered (corrected L W g) i.2 (l+2) β
  change |gradientJet (axisDiff i.2 (corrected L W g)) i.1 (l+1) α x| ≤ _
  rw [hβ]
  change |gradientJet (corrected L W g) i.2 (l+2) β x| ≤ _
  rw [hγ]
  exact ordered_corrected hg hx (fun α => hz α x hx)
    (fun j β => hh j β x hx) (fun j γ => ht j γ x hx) γ

end SarnakK.MixedCentral
