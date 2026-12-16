module

public import SarnakK.MarkWaveFixed

/-!
# Exceptions for simultaneous tests

A single exceptional set is valid for the whole finite family. The
size budget is linear in the number of tests. It applies before any
local wave or any coefficients of an observable have been chosen.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Filter
open scoped Classical BigOperators

variable {D L : Type} [Fintype D] [Fintype L] {R : D → Type} [∀ d, Fintype (R d)]

theorem density_union {ρ : ℝ} (hρ : 0 ≤ ρ) (A : L → ∀ d, R d → Prop) :
    density ρ (fun d r => ∃ l, A l d r) ≤ ∑ l, density ρ (A l) := by
  unfold density
  rw [← Finset.mul_sum,Finset.sum_comm (s := (Finset.univ : Finset L))]
  apply mul_le_mul_of_nonneg_left _ hρ
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset L))]
  refine Finset.sum_le_sum fun r _ => ?_
  have h (l : L) (_ : l ∈ Finset.univ) :
      (0:ℝ) ≤ if A l d r then (Fintype.card (R d):ℝ)⁻¹ else 0 := by split <;> positivity
  by_cases he : ∃ l, A l d r
  · obtain ⟨l,hl⟩ := he
    have hb := Finset.single_le_sum h (Finset.mem_univ l)
    rw [ite_eq_left hl] at hb
    rw [ite_eq_left (show ∃ l, A l d r from ⟨l,hl⟩)]
    exact hb
  · rw [ite_eq_right he]
    exact Finset.sum_nonneg h

variable {K : Type} [Field K] [NumberField K]

theorem simultaneous_rows (e : Coordinates K) (A : BallSupply K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i : ℕ in atTop,
      ∀ {ξ c : ℝ} {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)], A.Cell i ξ c P →
      ∀ {N : ℕ}, 2^i*(i+1)^7 ≤ N → ∀ {I : Type} [Fintype I]
      (f : I → ↥(cube e N) → ℝ) {b ε : ℝ}, 0 ≤ b → (∀ l x, |f l x| ≤ b) → 0 ≤ ε →
      ∃ E : ∀ d, PrimeAlphabet P d → Prop,
        ε * density (ratio K i) E ≤ Fintype.card I * (C*b / ((i:ℝ)+1)^2) ∧
        ∀ d r, ¬ E d r → ∀ l, ¬ bad (cubeClasses e P N) (f l) ε d r := by
  obtain ⟨C,hC,h⟩ := fixed_rows e A
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with i hi
  intro ξ c P _ H N hN I _ f b ε hb hf he
  let B := fun l => bad (cubeClasses e P N) (f l) ε
  refine ⟨fun d r => ∃ l, B l d r,?_,fun _ _ hr l hbad => hr ⟨l,hbad⟩⟩
  refine (mul_le_mul_of_nonneg_left (density_union (ratio_pos (K := K) i).le B) he).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun l _ => hi H hN hb (hf l) he)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end SarnakK.PrimeTransfer.MarkWave
