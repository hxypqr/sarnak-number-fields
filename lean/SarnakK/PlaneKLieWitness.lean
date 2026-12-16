module

public import SarnakK.PlaneKLieEnvelope
public import SarnakK.PlaneKLieQuotient

/-!
# A nilmanifold correlation yields a bounded coordinate table

All changes of scale, including the rational coefficients of the
second-kind multiplication and inversion formulas, are uniform in the
interval length, the function and the nilmanifold.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open Malcev PrimeTransfer PrimeTransfer.MarkWave MvPolynomial
open scoped Classical BigOperators

variable {σ : Type} {r s M D a b n : ℕ}

variable {T : Series} {c z N : ℕ}

def Correlation (T : Series) (s c N : ℕ) (δ : ℝ) (f : ℤ → ℂ) : Prop :=
  ∃ r : ℕ, (r:ℝ) ≤ cutoff δ ^ c ∧
    ∃ A : Model T r s (cap c δ), ∃ F : A.G ⧸ A.lattice → ℂ,
      A.Observable F ∧ ∃ g : ℤ → A.G, A.PolynomialOrbit g ∧
        (cap c δ:ℝ)⁻¹ ≤ ‖𝔼 n ∈ positiveInterval N, f n * F (g n)‖

def outputIndex (T : Series) (s c : ℕ) := orderIndex T s c * 11

theorem budget_eq (T : Series) (s c z : ℕ) : budget (outputIndex T s c) z =
    2^(((z+2)^orderIndex T s c)^11) := by rw [budget,outputIndex,pow_mul]

theorem Room.money {P : ℕ} (h : Room T r s M P) :
    r ≤ 2^(P^11) ∧ s ≤ 2^(P^11) ∧ M ≤ 2^(P^11) := by
  have hp : 2^P ≤ 2^(P^11) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)
  have hh := Nat.lt_two_pow_self.le.trans hp
  exact ⟨h.dim.trans hh, (Nat.le_succ s).trans (h.step.trans hh), h.basis.trans hp⟩

theorem step_le_budget (T : Series) (s c z : ℕ) : s ≤ budget (outputIndex T s c) z := by
  rw [budget_eq]
  exact (room_of_cutoff T s (z:=z) (c:=c) (r:=0)
    (by rw [Nat.cast_zero]; exact pow_nonneg (cutoff_pos _).le _)).money.2.1

theorem Correlation.coordinate {f : ℤ → ℂ} (hs : 0 < s)
    (h : Correlation T s c N (threshold z) f) :
    let D := budget (outputIndex T s c) z
    ∃ r ≤ D, ∃ A : Table r s D, ∃ F : A.G → ℂ, A.BoundedTest F ∧
      ∃ g : ℤ → A.G, A.Adapted g ∧ (D:ℝ)⁻¹ ≤ ‖𝔼 n ∈ positiveInterval N, f n * F (g n)‖ := by
  intro D
  obtain ⟨r,hr,A,F,hf,g,hg,hc⟩ := h
  have he := room_of_cutoff T s hr
  have hd := budget_eq T s c z
  have hm : cap c (threshold z) ≤ D := he.money.2.2.trans_eq hd.symm
  have h₁ := he.controls A.B (w:=Sum.elim A.B.wt A.B.wt)
    (by rintro (i|i) <;> exact A.B.pos i) (by simp)
  have h₂ := he.controls A.B A.B.pos (by simp)
  have ht := he.admissible A.B
  have hp := (he.final A.B).trans_eq hd.symm
  refine ⟨r,he.money.1.trans_eq hd.symm,A.table hs h₁ h₂ ht hp,fun x : A.G => F x,
    A.test hs h₁ h₂ ht hp hf hm,g,A.adapted hs h₁ h₂ ht hp hg,?_⟩
  exact (inv_anti₀ (Nat.cast_pos.mpr (cap_pos c (threshold z))) (Nat.cast_le.mpr hm)).trans hc

end SarnakK.Hecke.CoordinateInverse.Lie
