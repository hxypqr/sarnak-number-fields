module

public import SarnakK.RealizeKCost
public import SarnakK.RealizeKSelect
public import SarnakK.RaisingBridgeLawCode

/-!
# From actual nilsequences to a list chosen before the interval

The group, test and orbit may depend on the interval and the input
function. A representative of each occupied rational multiplication
code suffices. The correlation is unchanged, even though the group
chosen to realize the representative may differ from the original.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke.CoordinateInverse
open Malcev PrimeTransfer PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

variable {r s D C z u : ℕ}

namespace Table

variable (T : Table r s D)

structure Test (F : T.G → ℂ) : Prop where
  unit : ∀ x, ‖F x‖ ≤ 1
  periodic : ∀ x a, ChainLaw.IntegralAt T.law.coord a → F (x*a) = F x
  lip : ∀ x y, ‖F x - F y‖ ≤ D * ‖T.law.coord (x*y⁻¹)‖

theorem observable {F : T.G → ℂ} (hf : T.Test F) :
    T.pres.chart.Observable T.pres.L (F ∘ T.law.coord.symm) := by
  refine ⟨fun x => hf.unit _,?_,?_⟩
  · intro i x m
    obtain ⟨y,rfl⟩ := T.law.coord.surjective x
    have he := T.model.exactAction.power y i m
    change T.law.coord (y * T.system.gen i ^ m) = T.pres.chart.shift i (T.law.coord y) m at he
    rw [← he,Function.comp_apply,Function.comp_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact hf.periodic y _ ((T.model.integral _).mp (T.realize.axis i m))
  intro x y
  obtain ⟨a,rfl⟩ := T.law.coord.surjective x
  obtain ⟨b,rfl⟩ := T.law.coord.surjective y
  have he := T.model.exactAction.diff a b
  change T.pres.chart.displacement (T.law.coord a) (T.law.coord b) =
    T.law.coord (a*b⁻¹) at he
  rw [he,Function.comp_apply,Function.comp_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact hf.lip a b

def fixed (T : Table r s (budget C z)) (hr : r ≤ budget C z) (hs : s ≤ budget C z) :
    FixedLaw r s (inverseBound (C+3) z) :=
  ⟨T.system.chart,s,_,Nat.cast_nonneg (budget C z),T.realize,T.sized hr hs⟩

theorem available (T : Table r s (budget C z)) (hr : r ≤ budget C z) (hs : s ≤ budget C z) :
    Available s T.pres (inverseBound (C+3) z) :=
  ⟨T.positive,le_rfl,hs.trans (budget_le _ _),
    Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans (budget_two C z)),T.realize,T.sized hr hs⟩

theorem small (T : Table r s (budget C z)) (hr : r ≤ budget C z) (hs : s ≤ budget C z) :
    SmallPresentation T.pres (inverseBound (C+3) z) :=
  ⟨hr.trans (budget_le _ _),hs.trans (budget_le _ _),
    (T.sized hr hs).lip,(T.sized hr hs).modulus⟩

end Table

def Represents (p : Presentation) (w : ℤ → ℂ) : Prop :=
  ∃ F, p.chart.Observable p.L F ∧ ∃ x : ℤ → Space p.dim,
    Trajectory p.degree x ∧ ∀ n, F (x n) = w n

def Covers (T : Table r s D) (w : ℤ → ℂ) : Prop :=
  ∃ F : T.G → ℂ, T.Test F ∧ ∃ g : ℤ → T.G,
    Trajectory s (T.law.coord ∘ g) ∧ ∀ n, F (g n) = w n

theorem table_transfer (hr : r ≤ budget C z) (hs : s ≤ budget C z)
    {T U : Table r s (budget C z)} (he : (T.fixed hr hs).code = (U.fixed hr hs).code)
    {w : ℤ → ℂ} (hw : Covers T w) : Represents U.pres w := by
  obtain ⟨F,hF,g,hg,heq⟩ := hw
  refine ⟨F ∘ T.law.coord.symm,FixedLaw.transfer he le_rfl (T.observable hF),
    T.law.coord ∘ g,hg,?_⟩
  intro n
  simp only [Function.comp_apply,Equiv.symm_apply_apply,heq]

def Good (s u : ℕ) (p : Presentation) := SmallPresentation p u ∧ Available s p u

theorem list_dim (hr : r ≤ budget C z) (hs : s ≤ budget C z) :
    ∃ Γ : Finset Presentation, (∀ p ∈ Γ, Good s (inverseBound (C+3) z) p) ∧
      ∀ T : Table r s (budget C z), ∃ p ∈ Γ, ∀ w, Covers T w → Represents p w := by
  let code := fun T : Table r s (budget C z) => (T.fixed hr hs).code
  let I := ↥(Set.range code)
  let U := fun i : I => i.property.choose
  refine ⟨Finset.univ.image (fun i : I => (U i).pres),?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(U i).small hr hs,(U i).available hr hs⟩
  intro T
  let i : I := ⟨code T,Set.mem_range_self _⟩
  refine ⟨(U i).pres,Finset.mem_image_of_mem _ (Finset.mem_univ i),?_⟩
  exact fun _ => table_transfer hr hs (T := T) (U := U i) i.property.choose_spec.symm

theorem finite_list (hs : s ≤ budget C z) :
    ∃ Γ : Finset Presentation, (∀ p ∈ Γ, Good s (inverseBound (C+3) z) p) ∧
      ∀ r, r ≤ budget C z → ∀ T : Table r s (budget C z),
        ∃ p ∈ Γ, ∀ w, Covers T w → Represents p w := by
  choose Γ hΓ h using fun i : Fin (budget C z + 1) =>
    list_dim (Nat.le_of_lt_succ i.isLt) hs
  refine ⟨Finset.univ.biUnion Γ,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact hΓ i p hi
  intro r hr T
  let i : Fin (budget C z + 1) := ⟨r,Nat.lt_succ_of_le hr⟩
  obtain ⟨p,hp,he⟩ := h i T
  exact ⟨p,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hp⟩,he⟩

end SarnakK.Hecke.CoordinateInverse
