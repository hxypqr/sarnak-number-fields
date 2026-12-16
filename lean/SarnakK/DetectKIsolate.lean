module

public import SarnakK.DetectKProject

/-!
# Simultaneously selecting bounded integral frequencies
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Periodic
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

local notation "𝕋" => AddCircle (1:ℝ)
local notation "μ" => @haarAddCircle 1 inferInstance

variable {I : Type} [Fintype I] {M : ℕ} {f : (I → ℝ) → ℂ}


def SmallShift (f : (I → ℝ) → ℂ) (x : I → ℝ) (R : ℝ) :=
  ∀ y, ‖f (y+x) - f y‖ ≤ R

theorem SmallShift.component {x : I → ℝ} {R : ℝ} (h : SmallShift f x R)
    (hf : Good M f) (i : I) (k : ℤ) : SmallShift (project i k f) x R := by
  intro y
  apply hf.diff
  intro t
  rw [add_right_comm]
  exact h _

def budget (M n : ℕ) := M^(8^n)

theorem budget_ge (n : ℕ) : M ≤ budget M n :=
  Nat.le_self_pow (by positivity) _

theorem budget_step (M n : ℕ) : budget M (n+1) = budget M n ^ 8 := by
  rw [budget,budget,pow_succ,pow_mul]

theorem budget_mono {n r : ℕ} (hM : 0 < M) (hn : n ≤ r) :
    budget M n ≤ budget M r :=
  Nat.pow_le_pow_right hM (Nat.pow_le_pow_right (by decide) hn)

theorem isolate {j : I} {m : ℤ} (hM : 4 ≤ M) (hf : Good M f)
    (hm : m.natAbs ≤ M) (ha : Axis j m f) (h0 : (M:ℝ)⁻¹ ≤ ‖f 0‖)
    (S : Finset I) (hj : j ∉ S) :
    ∃ (k : I → ℤ) (g : (I → ℝ) → ℂ), k j = m ∧
      (∀ i, (k i).natAbs ≤ budget M S.card) ∧ Good M g ∧
      ((budget M S.card:ℝ))⁻¹ ≤ ‖g 0‖ ∧
      (∀ i ∈ insert j S, Axis i (k i) g) ∧
      ∀ x R, SmallShift f x R → SmallShift g x R := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => m,f,rfl,fun _ => hm.trans (budget_ge _),hf,?_,?_,fun _ _ h => h⟩
    · simpa [budget] using h0
    simpa using ha
  | @insert i S hi ih =>
    have hij : i ≠ j := fun h => hj (h ▸ Finset.mem_insert_self i S)
    obtain ⟨k,g,hk,hk',hg,hg₀,hs,ht⟩ := ih (fun h => hj (Finset.mem_insert_of_mem h))
    have hb := budget_ge (M := M) S.card
    have hp := hM.trans hb
    obtain ⟨l,hl,he⟩ := hg.select i hp hb hg₀
    rw [Finset.card_insert_of_notMem hi,budget_step]
    refine ⟨Function.update k i l,project i l g,?_,?_,hg.component _ _,?_,?_,?_⟩
    · rwa [Function.update_of_ne hij.symm]
    · intro a
      by_cases hai : a = i
      · rw [hai,Function.update_self]
        exact hl.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
      rw [Function.update_of_ne hai]
      exact (hk' a).trans (Nat.le_self_pow (by decide) _)
    · rwa [Nat.cast_pow]
    · intro a h
      by_cases hai : a = i
      · rw [hai,Function.update_self]
        exact hg.character _ _
      rw [Function.update_of_ne hai]
      exact (hs a (by simpa only [Finset.mem_insert,hai,false_or] using h)).preserve _ _
    exact fun x R h => (ht x R h).component hg _ _

theorem spectrum {j : I} {m : ℤ} (hM : 4 ≤ M) (hf : Good M f)
    (hm : m.natAbs ≤ M) (ha : Axis j m f) (h0 : (M:ℝ)⁻¹ ≤ ‖f 0‖)
    {r : ℕ} (hr : Fintype.card I ≤ r) :
    ∃ (k : I → ℤ) (g : (I → ℝ) → ℂ), k j = m ∧
      (∀ i, (k i).natAbs ≤ budget M r) ∧
      ((budget M r:ℝ))⁻¹ ≤ ‖g 0‖ ∧ (∀ i, Axis i (k i) g) ∧
      ∀ x R, SmallShift f x R → SmallShift g x R := by
  let S := Finset.univ.erase j
  obtain ⟨k,g,hk,hk',_,hg,hs,ht⟩ := isolate hM hf hm ha h0 S (Finset.notMem_erase _ _)
  have h := budget_mono (M := M) (n := S.card) (by omega)
    ((Finset.card_le_univ S).trans hr)
  have hp : 0 < budget M S.card := lt_of_lt_of_le (by omega) (budget_ge _)
  exact ⟨k,g,hk,fun i => (hk' i).trans h,
    (inv_anti₀ (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr h)).trans hg,
    fun i => hs i (by simp [S]),ht⟩

end SarnakK.PrimeTransfer.MarkWave.Periodic
