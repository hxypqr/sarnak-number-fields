module

public import SarnakK.CornerDirect
public import SarnakK.RowSignZero

/-!
# Reading the other corners through a finite quotient
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.DifferenceLaw
open Finset Filter
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {n : ℕ}

variable {H : Type} [AddCommGroup H] {B U E : Finset G} {ρ : G →+ H}

/-- A finite code for the value at the missing vertex. -/
def CornerTable (g : G → ℂ) (s m : ℕ) (δ : ℝ) : Prop :=
  ∃ π : G → Fin m, ∃ v : (BitFace s → Fin m) → ℂ, UnitTest v ∧
    ∀ x t, t.length = s → ‖g x - v (faceColours π s t x)‖ ≤ δ

def FitsCorners (B U : Finset G) (s : ℕ) (ρ : G →+ H) (L : H → G) : Prop :=
  ∀ x ∈ B, (L (ρ x) = x) ∧ (∀ a ∈ U, ∀ b ∈ U, L (ρ (x+a-b)) = x+a-b) ∧
    ∀ t : List G, t.length = s → (∀ h ∈ t, x+h ∈ U) → ∀ b : Fin s → Bool,
      L (ρ (x + faceSum b t)) = x + faceSum b t

theorem faceSum_mod (ρ : G →+ H) (b : Fin n → Bool) (t : List G) :
    ρ (faceSum b t) = faceSum b (t.map ρ) := by
  induction n generalizing t with
  | zero => simp [faceSum]
  | succ n ih =>
    cases t <;> simp [faceSum,apply_ite ρ,ih]

theorem singleton_lift {x : G} {t : List H}
    (ht : ∀ h ∈ t, ρ x + h ∈ U.image ρ) :
    ∃ w : List G, w.map ρ = t ∧ ∀ h ∈ w, x+h ∈ U := by
  induction t with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a t ih =>
    obtain ⟨u,hu,he⟩ := mem_image.mp (ht a (by simp))
    obtain ⟨w,hw,ho⟩ := ih (fun h hm => ht h (by simp [hm]))
    refine ⟨(u-x)::w, by simp [hw,he], ?_⟩
    rw [List.forall_mem_cons]
    exact ⟨by simpa using hu,ho⟩

theorem FitsCorners.read {L : H → G} (h : FitsCorners B U n ρ L)
    {x : G} (hx : x ∈ B) {t : List G} (ht : t.length = n)
    (hu : ∀ a ∈ t, x+a ∈ U) {α : Type} (π : G → α) :
    faceColours (π ∘ L) n (t.map ρ) (ρ x) = faceColours π n t x := by
  funext b
  simp only [faceColours,Function.comp_apply,← faceSum_mod,← map_add,
    (h x hx).2.2 t ht hu b.val]

end SarnakK.DifferenceLaw
