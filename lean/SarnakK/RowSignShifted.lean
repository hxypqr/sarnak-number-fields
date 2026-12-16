module

public import SarnakK.RowSignRigid

/-!
# Finite coding of relative horizontal shifts at a fixed pair of endpoints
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

def Shifted (A : Stage e r) (x a y b : 𝓞 K) (u : Zr) (T : ℝ) (k : ℕ) : Prop :=
  ∃ E D, Link A x a y b E u D T k

theorem Shifted.reverse (h : Shifted A x a y b u T k) :
    Shifted A y b x a (-u) T k := by
  obtain ⟨E,D,h⟩ := h
  exact ⟨_,_,h.reverse⟩

theorem Shifted.substitute (h : Shifted A x a y b u T k) (p : 𝓞 K) :
    Shifted A x (a*p) y (b*p) u T k := by
  obtain ⟨E,D,h⟩ := h
  exact ⟨_,_,h.substitute p⟩

theorem Shifted.compose (h : Shifted A x a y b u T k) (h' : Shifted A y b z c v T k) :
    Shifted A x a z c (v+u) (mergePrice A.law.scale T k) (k+k) := by
  obtain ⟨E,D,h⟩ := h
  obtain ⟨F,P,h'⟩ := h'
  obtain ⟨_,hh⟩ := h.compose h'
  exact ⟨_,_,hh⟩

theorem Shifted.mono (h : Shifted A x a y b u T k) {T' : ℝ} {k' : ℕ} (ht : T ≤ T')
    (hk : k ≤ k') : Shifted A x a y b u T' k' := by
  obtain ⟨E,D,h⟩ := h
  exact ⟨_,_,h.mono ht hk⟩

theorem Shifted.delta (h : Shifted A x (a*p) y (b*p) u T k)
    (h' : Shifted A x (a*q) y (b*q) v T k)
    (ha : a ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    ‖column u - column v‖ ≤ 2 * (T*2^k) := by
  obtain ⟨E,D,h⟩ := h.substitute q
  have h' := h'.substitute p
  rw [mul_right_comm a q p,mul_right_comm b q p] at h'
  obtain ⟨F,P,h'⟩ := h'
  exact h.delta h' (mul_ne_zero (mul_ne_zero ha hp) hq)

theorem Shifted.remove (h : Shifted A x (a*p) y (b*p) u T k)
    (h' : Shifted A x (a*q) y (b*q) u T k)
    (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (hne : rationalBelow p ≠ rationalBelow q) (ha : a ≠ 0)
    (hR : A.Room (a*p*q) T k) : Related A x b y a T k := by
  obtain ⟨E,D,h⟩ := h
  obtain ⟨F,P,h'⟩ := h'
  obtain ⟨E',D',hh⟩ := h.descend_pair h' hp hq hne ha hR
  exact ⟨_,_,_,hh⟩

def shiftCost (r : ℕ) (T : ℝ) (k : ℕ) : ℕ := (2 * ⌈2 * (T*2^k)⌉₊ + 1)^r

theorem code_shifts {α : Type} (s : α → Zr)
    (h : ∀ i j, ‖column (s i) - column (s j)‖ ≤ 2 * (T*2^k)) :
    ∃ f : α → Fin (shiftCost r T k), ∀ i j, f i = f j → s i = s j := by
  by_cases hα : Nonempty α
  · obtain ⟨a⟩ := hα
    let m := ⌈2 * (T*2^k)⌉₊
    let I := Finset.Icc (-(m:ℤ)) (m:ℤ)
    have hi : I.card = 2*m+1 := by unfold I; rw [Int.card_Icc]; omega
    have he : Fintype.card (Fin r → ↥I) = shiftCost r T k := by
      rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,hi]
      rfl
    have hb (i : α) (j : Fin r) : s i j - s a j ∈ I := by
      have hl := ((norm_le_pi_norm _ j).trans (h i a)).trans
        (show 2 * (T*2^k) ≤ (m:ℝ) from Nat.le_ceil _)
      rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hl
      unfold column at hl
      exact Finset.mem_Icc.mpr (by exact_mod_cast hl)
    let z (i : α) (j : Fin r) : ↥I := ⟨_,hb i j⟩
    refine ⟨fun i => Fintype.equivFinOfCardEq he (z i),?_⟩
    intro i j hij
    have ht := (Fintype.equivFinOfCardEq he).injective hij
    funext w
    have h₀ : s i w - s a w = s j w - s a w := congrArg Subtype.val (congrFun ht w)
    omega
  exact ⟨fun i => (hα ⟨i⟩).elim,fun i => (hα ⟨i⟩).elim⟩

end SarnakK.SimLift
