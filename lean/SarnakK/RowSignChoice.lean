module

public import SarnakK.RowSignCorrect
public import SarnakK.RowSignCongruences
public import SarnakK.RowSignNetwork

/-!
# The simultaneous lift from clusters with one distinguished prime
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

variable {I P : Finset (𝓞 K)}

/-- This is the combinatorial output needed from transport. The sets
are allowed to be empty at vertices not incident to a retained edge. -/
structure LiftChoice (A : Stage e r) (G H : Arcs I P)
    (marks : 𝓞 K → Finset ℕ) (c : ↥P) (S : 𝓞 K → Finset (↥I × ↥P)) (T : ℝ) (k : ℕ) : Prop where
  sub : H ⊆ G
  member : ∀ x, ∀ i ∈ S x, rationalBelow i.2.val ≠ rationalBelow c.val ∧
    rationalBelow i.2.val ∉ marks x ∧ Related A x c.val i.1.val i.2.val T k
  cluster : ∀ x, ∀ i ∈ S x, ∀ j ∈ S x, Related A i.1.val i.2.val j.1.val j.2.val T k
  transport : ∀ t ∈ H, rationalBelow t.1.2.val ∉ marks t.1.1.val ∧
    ∃ i ∈ S t.1.1.val, ∃ j ∈ S t.2.1.val, i.2 = j.2 ∧
      ((i.1,t.1.2),(j.1,t.2.2)) ∈ G

structure Safe (A : Stage e r) (P : Finset (𝓞 K))
    (marks : 𝓞 K → Finset ℕ) (T : ℝ) (k : ℕ) : Prop where
  prime : ∀ p ∈ P, Prime (Ideal.span {p})
  room : ∀ p ∈ P, ∀ q ∈ P,
    A.Room (p*q) (transitPrice A.law.scale T k) (k+k+(k+k))
  clear : ∀ x, ∀ p ∈ P, ∀ q ∈ P, rationalBelow p ∉ marks x → rationalBelow q ∉ marks x →
    A.Clear x (p*q) (transitPrice A.law.scale T k) (k+k+(k+k))

variable {A : Stage e r} {G H : Arcs I P} {marks : 𝓞 K → Finset ℕ}
    {c : ↥P} {S : 𝓞 K → Finset (↥I × ↥P)} {T : ℝ} {k : ℕ}

theorem Safe.nonzero (h : Safe A P marks T k) (p : ↥P) : p.val ≠ 0 :=
  mt Ideal.span_singleton_eq_bot.mpr (h.prime _ p.property).ne_zero

def OnGraph (A : Stage e r) (G : Arcs I P) (T : ℝ) (k : ℕ) : Prop :=
  ∀ t ∈ G, Related A t.1.1.val t.2.2.val t.2.1.val t.1.2.val T k

set_option maxHeartbeats 2500000 in
theorem LiftChoice.adjust (h : LiftChoice A G H marks c S T k) (hs : Safe A P marks T k)
    (hg : OnGraph A G T k) (E : ((↥I × ↥P) × (↥I × ↥P)) → PathV) (u : ((↥I × ↥P) × (↥I × ↥P)) → Zr) (D : ((↥I × ↥P) × (↥I × ↥P)) → Poly)
    (he : ∀ t ∈ H, Link A t.1.1.val t.1.2.val t.2.1.val t.2.2.val (E t) (u t) (D t) T k) :
    ∃ τ : 𝓞 K → Poly, (∀ x, PolyLevel e A.d A.M (τ x) ∧ (τ x).coeff 0 = 0) ∧
      ∀ t ∈ H, PolyLevel e A.d (A.M*c.val)
        (adjustPoly e t.2.2.val t.1.2.val (τ t.1.1.val) (τ t.2.1.val) (D t)) := by
  choose F v R hr using fun x (i : ↥(S x)) => (h.member x i.val i.property).2.2
  let b (x : 𝓞 K) (i : ↥(S x)) := i.val.2.val
  let src (t : ↥H) := t.val.1.1.val
  let dst (t : ↥H) := t.val.2.1.val
  have hb (x : 𝓞 K) (i : ↥(S x)) : b x i ∈ P := i.val.2.property
  have hn (x : 𝓞 K) (i : ↥(S x)) : rationalBelow (b x i) ∉ marks x :=
    (h.member x i.val i.property).2.1
  obtain ⟨τ,hτ,_,hfix⟩ := polynomial_lift (hs.prime _ c.property) src dst
    (fun t => t.val.2.2.val) (fun t => t.val.1.2.val) (fun t => D t.val)
    (fun x => ↥(S x)) b R (fun x i => hs.prime _ (hb x i))
    (fun x i => (h.member x i.val i.property).1) (fun x i => (hr x i).compare.level)
    (fun t => (he t.val t.property).compare.level)
    (fun x i j => (hr x i).triangle (hr x j) (h.cluster x i.val i.property j.val j.property)
      (mul_ne_zero (hs.nonzero _) (hs.nonzero _))
      (hs.clear x _ (hb x i) _ (hb x j) (hn x i) (hn x j))
      (hs.room _ (hb x i) _ (hb x j)))
    (fun t => by
      obtain ⟨hm,i,hi,j,hj,hij,hij'⟩ := h.transport t.val t.property
      refine ⟨⟨i,hi⟩,⟨j,hj⟩,congrArg Subtype.val hij,?_⟩
      have hw := hr (dst t) ⟨j,hj⟩
      change Link A _ j.2.val j.1.val _ _ _ _ _ _ at hw
      rw [← hij] at hw
      have hi' := (h.member _ i hi).2.1
      exact (he t.val t.property).quadrilateral (hr (src t) ⟨i,hi⟩) hw (hg _ hij')
        (mul_ne_zero (hs.nonzero _) (hs.nonzero _))
        (hs.clear _ _ t.val.1.2.property _ i.2.property hm hi')
        (hs.room _ t.val.1.2.property _ i.2.property))
  exact ⟨τ,hτ,fun t ht => hfix ⟨t,ht⟩⟩

end SarnakK.SimLift
