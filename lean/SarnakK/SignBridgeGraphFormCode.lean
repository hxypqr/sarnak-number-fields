module

public import SarnakK.RaisingBridgeHorizontalForm
public import SarnakK.RaisingBridgePolyCode

/-!
# Counting horizontal integer characters in fixed degree
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev ColourMatrix

variable {e : Coordinates K} {p : Presentation} {M : Realization p} {s r D h : ℕ}

open MvPolynomial

variable {t F : ℕ}

abbrev FormCode (r t F : ℕ) :=
  (Fin r → Fin (t+1)) → Fin (2*F+1)

def formCode (w : HorizontalForm M t F) : FormCode p.dim t F :=
  fun u => ⟨(w.P.coeff (readExponent u) + F).toNat,by
    have := w.height (readExponent u)
    omega⟩

theorem code_injective :
    Function.Injective (formCode (M := M) (t := t) (F := F)) := by
  intro x y he
  have hp : x.P = y.P := by
    ext m
    by_cases hm : m ∈ x.P.support ∨ m ∈ y.P.support
    · have hu (i) : m i ≤ t := by
        rcases hm with h|h
        · exact (monomial_le_degreeOf i h).trans ((degreeOf_le_totalDegree x.P i).trans x.degree)
        · exact (monomial_le_degreeOf i h).trans ((degreeOf_le_totalDegree y.P i).trans y.degree)
      let u (i : Fin p.dim) : Fin (t+1) := ⟨m i,Nat.lt_succ_of_le (hu i)⟩
      have h : readExponent u = m := by
        apply Finsupp.equivFunOnFinite.injective
        rw [readExponent,Equiv.apply_symm_apply]
        rfl
      have h₁ := congrArg Fin.val (congrFun he u)
      simp only [formCode,h] at h₁
      have := x.height m
      have := y.height m
      omega
    push Not at hm
    exact (not_ne_iff.mp (mt mem_support_iff.mpr hm.1)).trans
      (not_ne_iff.mp (mt mem_support_iff.mpr hm.2)).symm
  cases x; cases y; congr

instance formFintype : Fintype (HorizontalForm M t F) :=
  Fintype.ofInjective formCode code_injective

theorem form_count (M : Realization p) (t F : ℕ) :
    Fintype.card (HorizontalForm M t F) ≤ (2*F+1)^((t+1)^p.dim) := by
  refine (Fintype.card_le_of_injective _ (code_injective (M := M) (t := t) (F := F))).trans_eq ?_
  simp [FormCode]

def screening (r t q : ℕ) := (q+2)*((t+1)^r)+q+1

theorem form_budget {q : ℕ} (hr : p.dim = r) (M : Realization p)
    (t : ℕ) (hd : 2 ≤ D) :
    Fintype.card (HorizontalForm M t (D^q))*(Finset.Icc 1 (D^q)).card ≤
      D^(screening r t q) := by
  have hp : 1 ≤ D := by omega
  have h₁ : 2*D^q+1 ≤ D^(q+2) := by
    have h₂ := one_le_pow₀ hp (n := q)
    rw [pow_add]
    exact le_trans (by omega : 2*D^q+1 ≤ D^q*4)
      (Nat.mul_le_mul_left _ (by nlinarith only [hd]))
  have h₂ := form_count M t (D^q)
  rw [hr] at h₂
  unfold screening
  refine le_trans ?_ (Nat.pow_le_pow_right hp (Nat.le_succ _))
  rw [pow_add, pow_mul D (q+2)]
  exact Nat.mul_le_mul (h₂.trans (Nat.pow_le_pow_left h₁ _)) (by simp [Nat.card_Icc])

end SarnakK.PrimeTransfer.MarkGraph
