module

public import SarnakK.RowBridgeReplacement

/-!
# A row test may inspect the hits but not the individual residues
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] {Z : I → Type}
    [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)] (r : ∀ i, V → Z i)
    {M : ℝ}

def flagReading (W : I → Finset V) (v : V) : ∀ i, Z i :=
  if h : ∃ z : (∀ i, Z i), ∀ i, z i = r i v ↔ v ∈ W i then
    Classical.choose h
  else Classical.choice inferInstance

theorem flagReading_spec (u : V → ∀ i, Z i) (v : V) (i : I) :
    flagReading r (fun i => hitSet (r i) (fun x => u x i)) v i = r i v ↔
      u v i = r i v := by
  let W := fun i => hitSet (r i) (fun x => u x i)
  have h : ∃ z : (∀ i, Z i), ∀ j, z j = r j v ↔ v ∈ W j := by
    exact ⟨u v, fun j => by simp [W,hitSet]⟩
  change flagReading r W v i = _ ↔ _
  rw [flagReading,dite_eq_left h,Classical.choose_spec h i]
  simp [W,hitSet]

theorem replace_samples (hr : ∀ i, Function.Injective (r i)) (F : (V → ∀ i, Z i) → ℝ)
    (hM : 0 ≤ M) (hf : ∀ u, |F u| ≤ M)
    (hdep : ∀ u w, (∀ v i, u v i = r i v ↔ w v i = r i v) → F u = F w) :
    |(𝔼 z : (∀ i, Z i), F (fun _ => z)) - 𝔼 u : (V → ∀ i, Z i), F u| ≤
      ∑ i, 4 * M * ((Fintype.card V : ℝ) ^ 2 / (Fintype.card (Z i) : ℝ) ^ 2) := by
  let f (W : I → Finset V) := F (flagReading r W)
  let E : (∀ i, V → Z i) ≃ (V → ∀ i, Z i) :=
    ⟨fun u v i => u i v, fun w i v => w v i, fun _ => rfl, fun _ => rfl⟩
  have he (u : V → ∀ i, Z i) :
      f (fun i => hitSet (r i) (fun v => u v i)) = F u :=
    hdep _ _ (flagReading_spec r u)
  have h₁ (z : ∀ i, Z i) : f (fun i => hitSet (r i) (fun _ => z i)) =
      F (fun _ => z) := he (fun _ => z)
  have h₂ : (𝔼 u : (∀ i, V → Z i), f (fun i => hitSet (r i) (u i))) =
      𝔼 w, F w := Fintype.expect_equiv E _ _ fun u => he (E u)
  have h := replace_flags r f hr hM (fun _ => hf _)
  simp only [h₁,h₂] at h
  exact h

end SarnakK.RecordFit
