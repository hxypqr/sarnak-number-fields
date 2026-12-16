module

public import SarnakK.HeckeBridgeLogHeight

/-!
# Heights and weighted degrees of the inverse chart
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X₀" => F.space.coord

open PowerGrid MvPolynomial
variable {b j l : ℕ} {x y z a : G}

def correctionPoly : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X 0 + (MvPolynomial.X 1 - MvPolynomial.X 2)

def fixCost := (PolySize.bound correctionPoly).choose

def innerPrice (s k b : ℕ) := logPrice s k + k + b

def outerPrice (s k b : ℕ) := combine (innerPrice s k b) + fixCost + 3 + k + b

def expPrice (s k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => combine (outerPrice s k (expPrice s k n))

theorem expPrice_tower {k : ℕ → ℕ} (s n : ℕ) (hk : TowerBound k) :
    TowerBound (fun m => expPrice s (k m) n) := by
  induction n with
  | zero => exact TowerBound.const _
  | succ n ih =>
    have h := combine_tower (((logPrice_tower s hk).add hk).add ih)
    exact combine_tower ((((h.add (TowerBound.const fixCost)).add (TowerBound.const 3)).add hk).add ih)

theorem Arithmetic.approximateFormula (h : F.Arithmetic) (n : ℕ) (a : F.space.I) :
    Represented (id : (F.space.I → ℝ) → F.space.I → ℝ) (expPrice s k n)
      (fun v => X₀ (F.approximate v n) a) := by
  induction n generalizing a with
  | zero =>
    simp only [approximate,Equiv.apply_symm_apply]
    exact Represented.coord _ _
  | succ n ih =>
    let e' := id (α := F.space.I → ℝ)
    let u (v : F.space.I → ℝ) := F.approximate v n
    let q := expPrice s k n
    let B := innerPrice s k q
    have hq : q ≤ B := Nat.le_add_left _ _
    have hi : Fintype.card F.space.I ≤ B := F.card.trans (by unfold B innerPrice; omega)
    have h₀ : Represented e' (combine B) (fun v => F.logarithm (u v) a) := by
      have h' : Represented (fun v => X₀ (u v)) B (fun v => F.logarithm (u v) a) := by
        obtain ⟨p,hp,he⟩ := (h.logFormula a).mono
          (show logPrice s k ≤ B by unfold B innerPrice; omega)
        exact ⟨p,hp,fun v => he (u v)⟩
      exact h'.substitute hi hi (fun i => (ih i).mono hq)
    let V := outerPrice s k q
    have m : combine B + fixCost + 3 + k + q = V := rfl
    have h₁ : PolySize fixCost fixCost correctionPoly := (PolySize.bound _).choose_spec
    have h₂ : PolySize V V correctionPoly := h₁.mono (by omega) (by omega)
    let y (v : F.space.I → ℝ) := ![X₀ (u v) a,v a,F.logarithm (u v) a]
    apply Represented.plug h₂ (F.card.trans (by omega)) (by rw [Fintype.card_fin]; omega)
      (v := y)
    · intro i
      fin_cases i
      · exact (ih a).mono (show q ≤ V by omega)
      · exact (Represented.coord _ a).mono (by omega)
      exact h₀.mono (by omega)
    intro v
    rw [approximate,F.correct_coord]
    simp [correctionPoly,y,u]

theorem Arithmetic.approximate_path (h : F.Arithmetic)
    {v : 𝓞 K → F.space.I → ℝ}
    (hv : ∀ i, (Terms.monomials e (F.space.degree i)).Spans (fun t => v t i)) (n : ℕ) :
    (fun t => F.approximate (v t) n) ∈ S.paths := by
  induction n with
  | zero =>
    apply (F.space.graded _).mpr
    simpa only [approximate,Equiv.apply_symm_apply] using hv
  | succ n ih =>
    apply (F.space.graded _).mpr
    intro i
    simp only [approximate,F.correct_coord]
    have hu := (F.space.graded _).mp ih i
    have hw := h.logarithm_degree ih i
    simpa only [sub_eq_add_neg,neg_one_mul] using hu.plus ((hv i).plus (hw.scalar (-1)))

theorem Arithmetic.backward (h : F.Arithmetic) (a : F.space.I) :
    ∃ p, PolySize s (expPrice s k s) p ∧ weightedTotalDegree F.space.degree p ≤ F.space.degree a ∧
      ∀ x, X₀ x a = p.eval₂ (algebraMap ℚ ℝ) (F.logarithm x) := by
  obtain ⟨p,hp,he⟩ := h.approximateFormula s a
  have hw : weightedTotalDegree F.space.degree p ≤ F.space.degree a := by
    apply recover_degree (e := e)
    intro v hv
    simp only [id_eq] at he
    simp only [← he]
    exact (F.space.graded _).mp (h.approximate_path hv s) a
  refine ⟨p,Represented.graded h.degree_pos hp (hw.trans (F.degree_le a)),hw,?_⟩
  intro x
  have h' := he (F.logarithm x)
  dsimp only [id_eq] at h'
  rw [show F.approximate (F.logarithm x) s = x from h.logEquiv.left_inv x] at h'
  exact h'

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
