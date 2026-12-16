module

public import SarnakK.RowsKAlign

/-!
# Clearing the coordinate denominators simultaneously
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
open Overlap OrdinaryLaw MarkGraph Filter Flatten
variable {Z P S : Finset (𝓞 K)} {E G H : Arcs Z P}

variable {e : Coordinates K} {r b m n p q : ℕ} {A : Stage e r} {i : Fin r}
    {X T U : ℝ} {D : ℕ} {x : 𝓞 K} {W : Fin (Module.finrank ℚ K) → ℝ}

def commonCost (r p : ℕ) := p*r+p

theorem common_rows (hD : 1 ≤ D) (hdx : (D:ℝ) ≤ X)
    (ha : ∀ i : Fin r, Aligned A S b T U X D p i) :
    let q := commonCost r p
    ∃ c : ℕ, 0 < c ∧ c ≤ D^q ∧ ∃ V₀ : Fin r → J → ℝ, ‖V₀‖ ≤ X^q ∧
      ∀ x ∈ S, ∀ i : Fin r, RowFit A i x (c*b) (V₀ i) T U (X^q) ((D:ℝ)^q) := by
  intro q
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hx := hd.trans hdx
  have hh : ∀ i : Fin r, ∃ m : ℕ, 0 < m ∧ m ≤ D^p ∧ ∃ W : J → ℝ, ‖W‖ ≤ X^p ∧
      ∀ x ∈ S, RowFit A i x (m*b) W T U (X^p) ((D:ℝ)^p) := ha
  choose m hm hm' V₀ hw hf using hh
  let c := ∏ i, m i
  have hc : c ≤ D^(p*r) := by
    refine (Finset.prod_le_prod (fun i _ => hm' i)).trans ?_
    simp [pow_mul]
  have hc' : 0 < c := Finset.prod_pos (fun i _ => hm i)
  let d := fun i => c / m i
  have hd' (i) : d i * m i = c :=
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
  have h₁ (i) : (d i:ℝ) ≤ (D:ℝ)^(p*r) := by exact_mod_cast (Nat.div_le_self c (m i)).trans hc
  have h₂ (i) : (d i:ℝ) ≤ X^(p*r) := (h₁ i).trans (pow_le_pow_left₀ (by positivity) hdx _)
  refine ⟨c,hc',hc.trans (Nat.pow_le_pow_right hD (Nat.le_add_right ..)),
    fun i => (d i:ℝ) • V₀ i,?_,?_⟩
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [_root_.norm_smul,Real.norm_eq_abs,Nat.abs_cast]
    exact (mul_le_mul (h₂ i) (hw i) (norm_nonneg _) (by positivity)).trans_eq (pow_add ..).symm
  · intro x hx i
    have hv := (hf i x hx).scale (d i)
    rw [← mul_assoc,hd' i] at hv
    apply hv.mono
    · exact (mul_le_mul_of_nonneg_right (h₂ i) (by positivity)).trans_eq (pow_add ..).symm
    · exact (mul_le_mul_of_nonneg_right (h₁ i) (by positivity)).trans_eq (pow_add ..).symm

theorem assemble_rows (hD : 1 ≤ D) (hdx : (D:ℝ) ≤ X)
    (ha : ∀ i : Fin r, Aligned A S b T U X D p i) :
    let q := commonCost r p
    ∃ c : ℕ, 0 < c ∧ c ≤ D^q ∧
      ∃ (Q : 𝓞 K → (J → ℝ) → Fin r → ℝ) (V₀ : Fin r → J → ℝ),
        (∀ x ∈ S, ∀ i, IntFn A.d (fun t => Q x t i)) ∧
        RowHeight A S (c*b) Q (X^q) ∧ ‖V₀‖ ≤ X^q ∧
        RowChart (rowStage A (c*b) Q) V₀ S T U ((D:ℝ)^q) := by
  intro q
  obtain ⟨c,hc,hc',V₀,hw,hf⟩ := common_rows hD hdx ha
  unfold RowFit at hf
  choose! Q hQ hheight happ using hf
  refine ⟨c,hc,hc',fun x t i => Q x i t,V₀,hQ,hheight,hw,?_⟩
  intro x hx u hu
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  simp only [rowStage,shiftPoint_fst,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  exact happ x hx i u hu

end SarnakK.PrimeTransfer.ArchPeriod
