module

public import SarnakK.RowSignShifted

/-!
# Common neighbours and endpoint classes by relative shift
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

theorem Shifted.via (h : Shifted A x a z p u T k)
    (h' : Shifted A y a z q v T k) :
    Shifted A x (q*a) y (p*a) (u-v) (mergePrice A.law.scale T k) (k+k) := by
  have h₁ := h.substitute q
  have h₂ := h'.substitute p
  rw [mul_comm a q,mul_comm p q] at h₁
  rw [mul_comm a p] at h₂
  rw [sub_eq_neg_add]
  exact h₁.compose h₂.reverse

theorem Related.shift (h : Related A x b y a T k) :
    ∃ u, Shifted A x a y b u T k := by
  obtain ⟨E,u,D,h⟩ := h
  exact ⟨u,E,D,h⟩

variable {α : Type}

theorem many_shifts [Fintype α] (s : α → Zr) (f : α → 𝓞 K)
    (hf : ∀ i, Prime (Ideal.span {f i})) (ha : a ≠ 0)
    (H : ∀ i, Shifted A x (a*f i) y (b*f i) (s i) T k)
    (hR : ∀ i j, A.Room (a*f i*f j) T k)
    (hc : shiftCost r T k < (Finset.univ.image fun i => rationalBelow (f i)).card) :
    Related A x b y a T k := by
  have hn (i : α) : f i ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr (hf i).ne_zero
  obtain ⟨c,hc'⟩ := code_shifts (T := T) (k := k) s
    (fun i j => (H i).delta (H j) ha (hn i) (hn j))
  by_contra hbad
  have Hc (i j : α) (h : c i = c j) : rationalBelow (f i) = rationalBelow (f j) := by
    by_contra he
    have hh := H j
    rw [← hc' i j h] at hh
    exact hbad ((H i).remove hh (hf i) (hf j) he ha (hR i j))
  refine hc.not_ge (le_trans ?_ (show (Finset.univ.image c).card ≤ shiftCost r T k from
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)))
  let g (b : Fin (shiftCost r T k)) :=
    if h : ∃ i, c i = b then rationalBelow (f h.choose) else 0
  have he : (fun i => rationalBelow (f i)) = g ∘ c := by
    funext i
    have hm : ∃ j, c j = c i := ⟨i,rfl⟩
    rw [Function.comp_apply,show g (c i) = _ from dite_eq_left hm]
    exact Hc i _ hm.choose_spec.symm
  rw [he,← Finset.image_image]
  exact Finset.card_image_le

theorem common_neighbours [Fintype α] (z : α → 𝓞 K) (f : α → 𝓞 K)
    (hf : ∀ i, Prime (Ideal.span {f i})) (hq : q ≠ 0)
    (H : ∀ i, Related A x p (z i) (f i) T k ∧ Related A y q (z i) (f i) T k)
    (hR : ∀ i j, A.Room (q*f i*f j) (mergePrice A.law.scale T k) (k+k))
    (hc : shiftCost r (mergePrice A.law.scale T k) (k+k) <
      (Finset.univ.image fun i => rationalBelow (f i)).card) :
    Related A x p y q (mergePrice A.law.scale T k) (k+k) := by
  choose u hu using fun i => (H i).1.shift
  choose v hv using fun i => (H i).2.shift
  exact many_shifts (fun i => u i - v i) f hf hq (fun i => (hu i).via (hv i)) hR hc

set_option maxHeartbeats 900000 in
theorem middle_classes (z : α → 𝓞 K) (f : α → 𝓞 K)
    (hf : ∀ i, f i ≠ 0)
    (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (hne : rationalBelow p ≠ rationalBelow q)
    (H : ∀ i, Related A x p (z i) (f i) T k ∧ Related A y q (z i) (f i) T k)
    (hR : ∀ i, A.Room (f i*p*q) (mergePrice A.law.scale T k) (k+k)) :
    ∃ c : α → Fin (shiftCost r (mergePrice A.law.scale T k) (k+k)),
      ∀ i j, c i = c j →
        Related A (z i) (f i) (z j) (f j) (mergePrice A.law.scale T k) (k+k) := by
  choose u hu using fun i => (H i).1.shift
  choose v hv using fun i => (H i).2.shift
  have hh (i : α) := (hu i).via (hv i)
  have hq' : q ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr hq.ne_zero
  obtain ⟨c,hc⟩ := code_shifts (T := mergePrice A.law.scale T k) (k := k+k) (fun i => u i - v i)
    (fun i j => (hh i).delta (hh j) hq' (hf i) (hf j))
  refine ⟨c,?_⟩
  intro i j hij
  have he : -u i - -u j = -v i - -v j := by
    have hh' : u i - v i = u j - v j := hc i j hij
    rw [← sub_eq_zero,show -u i - -u j - (-v i - -v j) =
      (u j - v j) - (u i - v i) by abel,hh',sub_self]
  have h₁ := (hu i).reverse.via (hu j).reverse
  have h₂ := (hv i).reverse.via (hv j).reverse
  rw [he] at h₁
  exact h₁.remove h₂ hp hq hne (hf j) (hR j)

end SarnakK.SimLift
