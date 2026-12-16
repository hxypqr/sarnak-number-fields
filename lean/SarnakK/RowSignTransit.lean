module

public import SarnakK.RowSignNeighbours

/-!
# Three-comparison transport and the bound on exceptional prime colours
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

open TwoStep
open ColourMatrix (column)
variable {r d : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "Zr" => (Fin r → ℤ)
local notation "PathV" => ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

variable {e : Coordinates K}

variable {A : Stage e r} {x y z a b c p q : 𝓞 K} {T : ℝ} {k : ℕ}
    {E F : (Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ}
    {u v : Fin r → ℤ} {D P : MvPolynomial (Fin (Module.finrank ℚ K)) ℤ}

def transitPrice (C T : ℝ) (k : ℕ) : ℝ :=
  mergePrice C (mergePrice C T k) (k+k)

theorem transitPrice_ge {C : ℝ} (hc : 0 ≤ C) (ht : 1 ≤ T) (k : ℕ) :
    mergePrice C T k ≤ transitPrice C T k :=
  mergePrice_ge hc (ht.trans (mergePrice_ge hc ht _)) _

variable {x' y' : 𝓞 K} {w : Fin r → ℤ}

/-- Compose the two edges with the comparison on the source pair.
The label on the target is the only remaining common multiplier. -/
theorem Shifted.transit (H : Shifted A x q y p u T k)
    (H' : Shifted A x' q y' p v T k)
    (F : Shifted A x b x' a w T k) :
    Shifted A y (b*p) y' (a*p) (v+(w+ -u)) (transitPrice A.law.scale T k)
      (k+k+(k+k)) := by
  have ht : 1 ≤ T := by obtain ⟨_,_,h⟩ := H; exact h.control.one
  have h₁ := H.reverse.substitute b
  have h₂ := F.substitute q
  have h₃ := H'.substitute a
  rw [mul_comm p b,mul_comm q b] at h₁
  rw [mul_comm p a,mul_comm q a] at h₃
  exact (h₁.compose h₂).compose (h₃.mono (mergePrice_ge A.law.pos ht _) (Nat.le_add_right _ _))

theorem transport_neighbours {α : Type} [Fintype α]
    (x x' p q : α → 𝓞 K) (hp : ∀ i, Prime (Ideal.span {p i})) (hb : b ≠ 0)
    (H : ∀ i, Related A (x i) (p i) y (q i) T k ∧
      Related A (x' i) (p i) y' (q i) T k ∧ Related A (x i) a (x' i) b T k)
    (hR : ∀ i j, A.Room (b*p i*p j) (transitPrice A.law.scale T k) (k+k+(k+k)))
    (hc : shiftCost r (transitPrice A.law.scale T k) (k+k+(k+k)) <
      (Finset.univ.image fun i => rationalBelow (p i)).card) :
    Related A y a y' b (transitPrice A.law.scale T k) (k+k+(k+k)) := by
  choose u hu using fun i => (H i).1.shift
  choose v hv using fun i => (H i).2.1.shift
  choose w hw using fun i => (H i).2.2.shift
  exact many_shifts (fun i => v i + (w i + -u i)) p hp hb
    (fun i => (hu i).transit (hv i) (hw i)) hR hc

theorem transport_exception (P : Finset (𝓞 K)) (hp : ∀ i ∈ P, Prime (Ideal.span {i}))
    (hb : b ≠ 0)
    (H : ∀ i ∈ P, ∃ x x' q, Related A x i y q T k ∧
      Related A x' i y' q T k ∧ Related A x a x' b T k)
    (hR : ∀ i ∈ P, ∀ j ∈ P, A.Room (b*i*j) (transitPrice A.law.scale T k) (k+k+(k+k)))
    (hn : ¬Related A y a y' b (transitPrice A.law.scale T k) (k+k+(k+k))) :
    (P.image rationalBelow).card ≤
      shiftCost r (transitPrice A.law.scale T k) (k+k+(k+k)) := by
  choose x x' q h using fun i : ↥P => H i i.property
  by_contra! hc
  refine hn (transport_neighbours x x' Subtype.val q (fun i => hp i i.property) hb h
    (fun i j => hR i i.property j j.property) ?_)
  have he : (Finset.univ.image fun i : ↥P => rationalBelow i.val) = P.image rationalBelow := by
    ext u
    simp
  rwa [he]

end SarnakK.SimLift
