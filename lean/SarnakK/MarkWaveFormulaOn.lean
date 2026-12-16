module

public import SarnakK.MarkWaveSubstitution

/-!
# Polynomial identities along an arbitrary family of points

The intermediate coordinates in a composition need only be available
on the relevant family, which may be a proper subgroup of the ambient
group.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open MvPolynomial Hecke
open scoped Classical BigOperators

variable {I J L M Ω : Type} {s b : ℕ}

def FormulaOn (s b : ℕ) (x : Ω → I → ℝ) (y : Ω → J → ℝ) : Prop :=
  ∀ j, ∃ p, PolySize s b p ∧ ∀ t, y t j = p.eval₂ (algebraMap ℚ ℝ) (x t)

def tripleCost (s b : ℕ) := substitutionCost (s*s) (substitutionCost s b)

theorem tripleCost_tower {s b : ℕ → ℕ} (hs : TowerBound s) (hb : TowerBound b) :
    TowerBound (fun n => tripleCost (s n) (b n)) :=
  substitutionCost_tower (hs.mul hs) (substitutionCost_tower hs hb)

theorem le_tripleCost (s b : ℕ) : b ≤ tripleCost s b :=
  (le_substitutionCost s b).trans (le_substitutionCost _ _)

namespace FormulaOn

variable {x : Ω → I → ℝ} {y : Ω → J → ℝ} {z : Ω → L → ℝ} {w : Ω → M → ℝ}

theorem mono (h : FormulaOn s b x y) {s' b' : ℕ} (hs : s ≤ s') (hb : b ≤ b') :
    FormulaOn s' b' x y := by
  intro j
  obtain ⟨p,hp,he⟩ := h j
  exact ⟨p,hp.mono hs hb,he⟩

theorem restrict {Ω' : Type} (h : FormulaOn s b x y) (f : Ω' → Ω) :
    FormulaOn s b (x ∘ f) (y ∘ f) := by
  intro j
  obtain ⟨p,hp,he⟩ := h j
  exact ⟨p,hp,fun t => he (f t)⟩

theorem pair (h : FormulaOn s b x y) (hb : 0 < b) :
    FormulaOn s b (fun v : Ω × Ω => Sum.elim (x v.1) (x v.2))
      (fun v => Sum.elim (y v.1) (y v.2)) := by
  rintro (j|j)
  · obtain ⟨p,hp,he⟩ := h j
    refine ⟨_,hp.inject Sum.inl_injective hb,fun v => ?_⟩
    rw [eval₂_rename]
    exact he v.1
  obtain ⟨p,hp,he⟩ := h j
  refine ⟨_,hp.inject Sum.inr_injective hb,fun v => ?_⟩
  rw [eval₂_rename]
  exact he v.2

theorem comp [Fintype I] [Fintype J] (h : FormulaOn s b x y) (g : FormulaOn s b y z)
    (hi : Fintype.card I ≤ b) (hj : Fintype.card J ≤ b) :
    FormulaOn (s*s) (substitutionCost s b) x z := by
  choose p hp he using h
  intro l
  obtain ⟨q,hq,hf⟩ := g l
  refine ⟨_,hq.compose hp hj hi,fun t => ?_⟩
  have ha : (bind₁ p q).eval₂ (algebraMap ℚ ℝ) (x t) =
      q.eval₂ (algebraMap ℚ ℝ) (fun i => (p i).eval₂ (algebraMap ℚ ℝ) (x t)) := by
    simpa only [aeval_def] using aeval_bind₁ (x t) p q
  rw [hf,ha,show y t = _ from funext (fun j => he j t)]

theorem triple [Fintype I] [Fintype J] [Fintype L] (h : FormulaOn s b x y)
    (g : FormulaOn s b y z) (f : FormulaOn s b z w) (hi : Fintype.card I ≤ b)
    (hj : Fintype.card J ≤ b) (hl : Fintype.card L ≤ b) :
    FormulaOn (s*s*(s*s)) (tripleCost s b) x w := by
  have ha := le_substitutionCost s b
  have hs : s ≤ s*s := by simpa only [pow_two] using Nat.le_self_pow (by decide : 2 ≠ 0) s
  exact (h.comp g hi hj).comp (f.mono hs ha) (hi.trans ha) (hl.trans ha)

end FormulaOn
end SarnakK.PrimeTransfer.MarkWave
