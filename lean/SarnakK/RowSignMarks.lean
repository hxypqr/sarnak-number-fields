module

public import SarnakK.RowSignShifted
public import SarnakK.RowSignProducts

/-!
# Marking a bounded number of colours suffices for two-label uniqueness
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

open Overlap

def SkewLaw.forms (L : SkewLaw r) (T : ℝ) (k : ℕ) : Finset Zr :=
  let m := ⌈2 * (T*2^k)⌉₊
  (Finset.Icc (fun _ => -(m:ℤ)) (fun _ => (m:ℤ))).filter fun s => form L.B (column s) ≠ 0

theorem SkewLaw.forms_card (L : SkewLaw r) (T : ℝ) (k : ℕ) :
    (L.forms T k).card ≤ shiftCost r T k := by
  refine bounded_forms_card (H := ⌈2 * (T*2^k)⌉₊) _ ?_
  intro s hs i
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
  exact abs_le.mpr ⟨hl i,hu i⟩

theorem SkewLaw.mem_forms (L : SkewLaw r) (h : ‖column u‖ ≤ 2 * (T*2^k))
    (hne : form L.B (column u) ≠ 0) : u ∈ L.forms T k := by
  have hh (i : Fin r) : |u i| ≤ (⌈2 * (T*2^k)⌉₊:ℤ) := by
    have hi := ((norm_le_pi_norm (column u) i).trans h).trans (Nat.le_ceil _)
    rw [Real.norm_eq_abs,column] at hi
    exact_mod_cast hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨fun i => (abs_le.mp (hh i)).1,fun i => (abs_le.mp (hh i)).2⟩,hne⟩

def Stage.test (A : Stage e r) (x : 𝓞 K) (s : Zr) (t : V) : ℝ :=
  form A.law.B (column s) (A.g x t).1

def Stage.Free (A : Stage e r) (x : 𝓞 K) (T : ℝ) (k : ℕ) : Prop :=
  ∀ s ∈ A.law.forms T k, ¬ Horizontal.Relation A.d (A.test x s)
    (Metric.closedBall (rawTime e x) A.h) 1 (A.price T k)

def Stage.Clear (A : Stage e r) (x a : 𝓞 K) (T : ℝ) (k : ℕ) : Prop :=
  ∀ s ∈ A.law.forms T k, ¬ Horizontal.Marked e A.d (A.test x s)
    (Metric.closedBall (rawTime e x) A.h) 1 (A.price T k) a

theorem Stage.Free.mark (H : A.Free x T k) (P : Finset (𝓞 K))
    (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hfit : ∀ p ∈ P, ∀ q ∈ P, ∀ a ∈ P, ∀ b ∈ P,
      ‖timeMul e (p*q*(a*b))‖ * gridWidth A.d (2*A.price T k) ≤ A.h) :
    ∃ C : Finset ℕ, C.card ≤ 2 * shiftCost r T k ∧
      ∀ p ∈ P, ∀ q ∈ P, rationalBelow p ∉ C → rationalBelow q ∉ C → A.Clear x (p*q) T k := by
  let bad (s : Zr) (u : 𝓞 K × 𝓞 K) := u.1 ∈ P ∧ u.2 ∈ P ∧
    Horizontal.Marked e A.d (A.test x s) (Metric.closedBall (rawTime e x) A.h)
      1 (A.price T k) (u.1*u.2)
  let col (u : 𝓞 K × 𝓞 K) : Finset ℕ := {rationalBelow u.1,rationalBelow u.2}
  have hsize (s : Zr) (_hs : s ∈ A.law.forms T k) (u : 𝓞 K × 𝓞 K) (_ : bad s u) :
      (col u).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hpair (s : Zr) (hs : s ∈ A.law.forms T k) (u v : 𝓞 K × 𝓞 K)
      (hu : bad s u) (hv : bad s v) (hc : Disjoint (col u) (col v)) : False :=
    H s hs (relation_of_products e (hp _ hu.1) (hp _ hu.2.1) (hp _ hv.1) (hp _ hv.2.1)
      hc (hfit _ hu.1 _ hu.2.1 _ hv.1 _ hv.2.1) hu.2.2 hv.2.2)
  obtain ⟨C,hC,hit⟩ := forbidden_colours (A.law.forms T k) col bad hsize hpair
  refine ⟨C,hC.trans (Nat.mul_le_mul_left _ (A.law.forms_card T k)),?_⟩
  intro p hp q hq hp' hq' s hs h
  apply hit s hs (p,q) _ ⟨hp,hq,h⟩
  exact Finset.disjoint_left.mpr fun i hi hi' => by
    simp only [col,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact hp' hi'
    exact hq' hi'

end SarnakK.SimLift
