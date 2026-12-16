module

public import Mathlib

/-!
# Keeping the public row fixed while drawing fresh independent marks
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {I B J : Type} {Z : I → Type} [DecidableEq I]

def freeze (S : Finset I) (z u : ∀ i, Z i) (i : I) : Z i :=
  if i ∈ S then z i else u i

theorem freeze_twice (S : Finset I) (z u : ∀ i, Z i) :
    freeze S (freeze S z u) (freeze S u z) = z := by
  funext i
  by_cases h : i ∈ S <;> simp [freeze,h]

theorem freeze_agree (S : Finset I) (z u : ∀ i, Z i) {i : I} (hi : i ∈ S) :
    freeze S z u i = z i := ite_eq_left hi

theorem freeze_fresh (S : Finset I) (z u : ∀ i, Z i) {i : I} (hi : i ∉ S) :
    freeze S z u i = u i := ite_eq_right hi

variable [Fintype I] [∀ i, Fintype (Z i)]

theorem freeze_mean (S : Finset I) (f : (∀ i, Z i) → (∀ i, Z i) → ℝ) :
    (𝔼 z, 𝔼 u, f (freeze S z u) (freeze S u z)) = 𝔼 z, 𝔼 u, f z u := by
  let swap (x : (∀ i, Z i) × (∀ i, Z i)) :=
    (freeze S x.1 x.2,freeze S x.2 x.1)
  have hi : Function.Involutive swap := by
    rintro ⟨z,u⟩
    simp only [swap,freeze_twice]
  let E : Equiv.Perm ((∀ i, Z i) × (∀ i, Z i)) := ⟨swap,swap,hi,hi⟩
  have h := Fintype.expect_equiv E (fun x => f (swap x).1 (swap x).2)
    (fun x => f x.1 x.2) (fun _ => rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at h
  exact h

variable [Fintype B] [∀ i, Nonempty (Z i)]

/-- No finiteness of the test space is needed at this stage. The
conditional majorants may have entirely different values for different
row starts. Averaging over the unused part gives a single table. -/
theorem frozen_envelope (S : B → Finset I)
    (P : B → (∀ i, Z i) → J → ℝ) (C : B → (∀ i, Z i) → ℝ)
    (h : ∀ b z, ∃ g : (∀ i, Z i) → ℝ, (𝔼 u, g u) ≤ C b z ∧
      ∀ u j, P b (freeze (S b) z u) j ≤ g u) :
    ∃ H : B → (∀ i, Z i) → ℝ, (𝔼 b, 𝔼 z, H b z) ≤ (𝔼 b, 𝔼 z, C b z) ∧
      ∀ b z j, P b z j ≤ H b z := by
  choose g hg using h
  let H (b : B) (z : ∀ i, Z i) := 𝔼 u, g b (freeze (S b) z u) (freeze (S b) u z)
  refine ⟨H,Finset.expect_le_expect (fun b _ => ?_),?_⟩
  · exact (freeze_mean (S b) (g b)).trans_le
      (Finset.expect_le_expect fun z _ => (hg b z).1)
  · intro b z j
    refine (Fintype.expect_const (ι := ∀ i, Z i) (P b z j)).symm.le.trans ?_
    refine Finset.expect_le_expect fun u _ => ?_
    have hh := (hg b (freeze (S b) z u)).2 (freeze (S b) u z) j
    rw [freeze_twice] at hh
    exact hh


theorem fresh_mean (S : Finset I)
    (f : (∀ i : {i // i ∉ S}, Z i.val) → ℝ) :
    (𝔼 z : (∀ i, Z i), f (fun i => z i.val)) = 𝔼 x, f x := by
  let E := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) Z
  have he := Fintype.expect_equiv E (fun z => f (fun i => z i.val))
    (fun p => f p.2) (fun _ => rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product] at he
  simpa only [Fintype.expect_const] using he

theorem frozen_fresh_envelope (S : Finset I)
    (P : B → (∀ i, Z i) → J → ℝ) (C : B → (∀ i, Z i) → ℝ)
    (h : ∀ b z, ∃ g : (∀ i : {i // i ∉ S}, Z i.val) → ℝ,
      (𝔼 u, g u) ≤ C b z ∧ ∀ u j, P b (freeze S z u) j ≤ g (fun i => u i.val)) :
    ∃ H : B → (∀ i, Z i) → ℝ, (𝔼 b, 𝔼 z, H b z) ≤ (𝔼 b, 𝔼 z, C b z) ∧
      ∀ b z j, P b z j ≤ H b z := by
  refine frozen_envelope (fun _ => S) P C fun b z => ?_
  obtain ⟨g,hg,hP⟩ := h b z
  exact ⟨fun u => g (fun i => u i.val),(fresh_mean S g).trans_le hg,hP⟩

end SarnakK.RecordFit
