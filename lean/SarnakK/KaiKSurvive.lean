module

public import SarnakK.MixedKKaiResidue
public import SarnakK.MixedKKaiScale

/-!
# Local survival of all marked cube vertices in a fixed class
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators

variable (K : Type) [Field K] [NumberField K] {m : ℕ}
local notation "dK" => Module.finrank ℚ K

variable (w : ℕ) (S : Finset (Finset (Fin m))) (b : CubeSpace (𝓞 K) m)

def survive (p : ℕ) (y : CubeSpace (ModRing K p) m) :=
  if hp : p.Prime then
    let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    ∏ v ∈ S, (1 - bad (form v (modCube K p b + (classModulus w : ModRing K p) • y)))
  else 1

def a (p : ℕ) :=
  if hp : p.Prime then
    let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    𝔼 y, (1 - survive K w S b p y)
  else 0

theorem survive_prime {p : ℕ} [fi : Fintype (ModRing K p)] (hp : p.Prime)
    (y : CubeSpace (ModRing K p) m) :
    survive K w S b p y =
      ∏ v ∈ S, (1 - bad (form v (modCube K p b + (classModulus w : ModRing K p) • y))) := by
  rw [survive,dite_eq_left hp]
  have he : fi = @Fintype.ofFinite _ (modRing_finite K hp.pos) := Subsingleton.elim _ _
  subst fi
  rfl

theorem survive_cases (p : ℕ) (y : CubeSpace (ModRing K p) m) :
    survive K w S b p y = 0 ∨ survive K w S b p y = 1 := by
  by_cases hp : p.Prime
  swap
  · simp [survive,hp]
  let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
  rw [survive_prime K w S b hp]
  by_cases h : ∀ v ∈ S,
      IsUnit (form v (modCube K p b + (classModulus w : ModRing K p) • y))
  · exact Or.inr (Finset.prod_eq_one fun v hv => by simp [bad,h v hv])
  push Not at h
  obtain ⟨v,hv,hv'⟩ := h
  exact Or.inl (Finset.prod_eq_zero hv (by simp [bad,hv']))

theorem survive_mem (p : ℕ) (y : CubeSpace (ModRing K p) m) :
    survive K w S b p y ∈ Set.Icc (0:ℝ) 1 := by
  rcases survive_cases K w S b p y with h|h <;> simp [h]

theorem a_prime {p : ℕ} [fi : Fintype (ModRing K p)] (hp : p.Prime) :
    a K w S b p = 𝔼 y, (1 - survive K w S b p y) := by
  rw [a,dite_eq_left hp]
  have he : fi = @Fintype.ofFinite _ (modRing_finite K hp.pos) := Subsingleton.elim _ _
  subst fi
  rfl

theorem a_mem (p : ℕ) : a K w S b p ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hp : p.Prime
  · let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    rw [a_prime K w S b hp]
    exact ⟨Finset.expect_nonneg fun y _ => sub_nonneg.mpr (survive_mem K w S b p y).2,
      Finset.expect_le Finset.univ_nonempty fun y _ =>
        sub_le_self _ (survive_mem K w S b p y).1⟩
  simp [a,hp]

end SarnakK.PrimeClasses.Kai
