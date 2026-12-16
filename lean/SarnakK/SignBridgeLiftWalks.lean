module

public import SarnakK.SignBridgeLiftTriples

/-!
# Counting different-colour walks with the locations oriented by the opposite labels
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

def switched (G : Graph V P) : Graph V P := G.image flip

omit [Fintype V] [Fintype P] in
@[simp]
theorem mem_switched {e : Arrow V P} : e ∈ switched G ↔ flip e ∈ G := by
  constructor
  · intro h
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
    exact hg
  exact fun h => Finset.mem_image.mpr ⟨_,h,rfl⟩

omit [Fintype V] [Fintype P] in
theorem Simple.switch (h : Simple G) : Simple (switched G) := by
  constructor
  · rintro ⟨x,p⟩ ⟨y,q⟩ ⟨z,r⟩ ha hb he
    change q = r at he
    subst r
    have hu := h.unique (x,q) (y,p) (z,p) (mem_switched.mp ha) (mem_switched.mp hb) rfl
    have hy := congrArg Prod.fst hu
    exact Prod.ext hy rfl
  intro x y he
  exact mem_switched.mpr (h.symmetric _ _ (mem_switched.mp he))

def fan (G : Graph V P) (x : V) := G.filter fun e => e.1.1 = x

omit [Fintype P] in
theorem fan_count (G : Graph V P) (x : V) :
    (outgoing (switched G) Prod.fst Finset.univ x).card = (fan G x).card := by
  have he : outgoing (switched G) Prod.fst Finset.univ x = (fan G x).image flip := by
    ext e
    have h : e ∈ (fan G x).image flip ↔ flip e ∈ fan G x := mem_switched
    rw [h]
    simp only [outgoing,induced,Finset.mem_filter,Finset.mem_univ,and_true,mem_switched,fan]
    rfl
  rw [he]
  exact Finset.card_image_iff.mpr (Function.LeftInverse.injective flip_flip).injOn

def walks (G : Graph V P) (χ : P → ℕ) (U : Finset V) :=
  differentWalks (switched G) Prod.fst Prod.snd Finset.univ U Finset.univ χ

theorem Simple.walks_lower (h : Simple G) {U : Finset V} {d : ℕ}
    (hc : colourCap χ d Finset.univ) (hp : 0 < (Fintype.card P:ℝ))
    {t Z : ℝ} (ht : 0 ≤ t) (h₁ : t/2*Z ≤ U.card) (h₂ : (U.card:ℝ) ≤ Z)
    (hg : ∀ x ∈ U, t/2*(Fintype.card P:ℝ)^2 ≤ (fan G x).card) :
    t^3*Z*(Fintype.card P:ℝ)^3/8 - d*Z*(Fintype.card P:ℝ)^2 ≤
      (walks G χ U).card := by
  have hh : ∀ x ∈ U, t/2*((Finset.univ : Finset P).card:ℝ)^2 ≤
      (outgoing (switched G) Prod.fst Finset.univ x).card := by
    intro x hx
    rw [fan_count,Finset.card_univ]
    exact hg x hx
  have hl := middle_different_lower (switched G) Prod.fst Prod.snd Finset.univ
    (fun _ _ => Prod.ext) h.switch.unique U Finset.univ (fun _ => Finset.mem_univ _)
    χ (D := d) (fun p _ => by convert hc (χ p) using 1; congr 3) (by rw [Finset.card_univ]; exact hp) ht h₁ h₂ hh
  rw [Finset.card_univ] at hl
  exact hl

theorem walks_spec {U : Finset V} {e f : Arrow V P} (hw : (e,f) ∈ walks G χ U) :
    e ∈ switched G ∧ f ∈ switched G ∧ e.1 = f.1 ∧ e.1.1 ∈ U ∧ χ e.2.2 ≠ χ f.2.2 := by
  obtain ⟨h₁,h₂,h₃,h₄,_,h₅⟩ := different_walk_spec (switched G) Prod.fst Prod.snd
    Finset.univ (fun _ _ => Prod.ext) U Finset.univ χ hw
  exact ⟨(Finset.mem_filter.mp h₁).1,(Finset.mem_filter.mp h₂).1,h₃,h₄,h₅⟩

end SarnakK.SimLift
