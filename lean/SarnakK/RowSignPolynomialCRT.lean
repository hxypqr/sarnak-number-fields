module

public import SarnakK.RowSignLevels

/-!
# One simultaneous polynomial CRT correction for all neighbours and edges
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Horizontal

def adjustPoly (e : Coordinates K) (p q : 𝓞 K) (X Y D : Poly) : Poly :=
  D + pull e q X - pull e p Y

theorem adjust_zero (e : Coordinates K) (p q : 𝓞 K) (D : Poly) :
    adjustPoly e p q 0 0 D = D := by simp [adjustPoly,pull]

theorem adjust_add (e : Coordinates K) (p q : 𝓞 K) (X Y X' Y' D : Poly) :
    adjustPoly e p q X' Y' (adjustPoly e p q X Y D) =
      adjustPoly e p q (X+X') (Y+Y') D := by
  simp only [adjustPoly,pull,map_add]
  abel

theorem adjust_constant (e : Coordinates K) (p q : 𝓞 K) {X Y : Poly} (D : Poly)
    (hx : X.coeff 0 = 0) (hy : Y.coeff 0 = 0) :
    (adjustPoly e p q X Y D).coeff 0 = D.coeff 0 := by
  rw [adjustPoly,coeff_sub,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,pull_zero,pull_zero,
    hx,hy,add_zero,sub_zero]

theorem PolyLevel.adjust {d : ℕ} {e : Coordinates K} {M : 𝓞 K} {X Y D : Poly}
    (p q : 𝓞 K) (hx : PolyLevel e d M X)
    (hy : PolyLevel e d M Y) (hD : PolyLevel e d M D) :
    PolyLevel e d M (adjustPoly e p q X Y D) :=
  (hD.add (hx.substitute q)).sub (hy.substitute p)

variable {α β : Type} {e : Coordinates K} {M P : 𝓞 K} {d : ℕ}

set_option maxHeartbeats 1200000 in
theorem polynomial_lift (hP : Prime (Ideal.span {P}))
    (src dst : β → α) (p q : β → 𝓞 K) (F : β → Poly)
    (B : α → Type) (b : ∀ x, B x → 𝓞 K) (D : ∀ x, B x → Poly)
    (hb : ∀ x i, Prime (Ideal.span {b x i})) (hc : ∀ x i, rationalBelow (b x i) ≠ rationalBelow P)
    (hD : ∀ x i, PolyLevel e d M (D x i)) (hF : ∀ t, PolyLevel e d M (F t))
    (hcompat : ∀ x i l, PolyLevel e d (M*P)
      (pull e (b x i) (D x l) - pull e (b x l) (D x i)))
    (htransport : ∀ t, ∃ i : B (src t), ∃ l : B (dst t), b (src t) i = b (dst t) l ∧
      PolyLevel e d (M*P) (pull e (b (src t) i) (F t) - pull e (q t) (D (src t) i) +
        pull e (p t) (D (dst t) l))) :
    ∃ τ : α → Poly, (∀ x, PolyLevel e d M (τ x) ∧ (τ x).coeff 0 = 0) ∧
      (∀ x i, PolyLevel e d (M*P) (D x i + pull e (b x i) (τ x))) ∧
      ∀ t, PolyLevel e d (M*P) (adjustPoly e (p t) (q t) (τ (src t)) (τ (dst t)) (F t)) := by
  obtain ⟨u,hu,hfix,hadj⟩ := ColourMatrix.graph_lift (allPull_colour e d) M hP
    src dst p q (fun t => blocks d (F t)) B b (fun x i => blocks d (D x i)) hb hc
    (fun x i => (hD x i).blocks_level) (fun t => (hF t).blocks_level)
    (fun x i l => by
      have h := (hcompat x i l).blocks_level
      rwa [blocks_sub,pull_blocks,pull_blocks] at h)
    (fun t => by
      obtain ⟨i,l,he,ht⟩ := htransport t
      refine ⟨i,l,he,?_⟩
      have h := ht.blocks_level
      rwa [blocks_add,blocks_sub,pull_blocks,pull_blocks,pull_blocks] at h)
  have hτ (x : α) : PolyLevel e d M (combine (u x)) := by
    apply PolyLevel.of_blocks (combine_degree _)
    rw [blocks_combine]
    exact hu x
  refine ⟨fun x => combine (u x),fun x => ⟨hτ x,combine_zero _⟩,?_,?_⟩
  · intro x i
    apply PolyLevel.of_blocks ((hD x i).add ((hτ x).substitute _)).degree
    rw [blocks_add,pull_blocks,blocks_combine]
    exact hfix x i
  intro t
  apply PolyLevel.of_blocks (PolyLevel.adjust _ _ (hτ _) (hτ _) (hF t)).degree
  rw [adjustPoly,blocks_sub,blocks_add,pull_blocks,pull_blocks,blocks_combine,blocks_combine]
  exact hadj t

end SarnakK.SimLift
