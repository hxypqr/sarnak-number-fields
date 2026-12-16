module

public import SarnakK.DetectKTight

/-! # A quantitative return-time theorem for polynomial phases -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators

open Central Periodic OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)

open Lifting Lifting.Interpolation
variable {L j d B q : ℕ} {f : 𝓞 K → ℝ}

open AddCircle Vertical
open scoped ComplexConjugate

variable {M H W : ℕ} {ε : ℝ}


theorem span_multiple (hf : (Terms.monomials e d).Spans f) (i : ℕ) :
    (Terms.monomials e d).Spans (mult i f) := by
  obtain ⟨a,rfl⟩ := hf
  refine ⟨fun k => i * a k,?_⟩
  funext t
  simp only [mult,Terms.eval,Finset.mul_sum,mul_assoc]

omit [NumberField K] in
theorem part_multiple (f : 𝓞 K → ℝ) (d j i : ℕ) (x : 𝓞 K) :
    part d j (mult i f) x = i * part d j f x := by
  change part d j ((i:ℝ) • f) x = _
  rw [map_smul,Pi.smul_apply,smul_eq_mul]

theorem frequent_coefficients (e : Coordinates K) (d : ℕ) (S : Finset (𝓞 K)) :
    ∃ E : ℕ, ∀ M L : ℕ, 2 ≤ M → M^E ≤ L → ∀ ε : ℝ, 0 < ε → (M:ℝ)^E*ε ≤ 1 →
      ∀ f : 𝓞 K → ℝ, (Terms.monomials e d).Spans f → Frequent e L M ε f →
      ∀ x ∈ S, ∀ j, 0 < j → j ≤ d → Tight L j (M^E) ε (part d j f x) := by
  obtain ⟨I,hI⟩ := coefficients e d S
  have hc := (Cost.const 16).mul Cost.param
  have hw := hc.pow I
  obtain ⟨E,hE⟩ := hw.add ((Cost.const 32).mul (Cost.gain (hc.mul hw) hw hw))
  refine ⟨E,?_⟩
  intro M L hM hL ε he hs f hf hh x hx j hj hj'
  let W := (16*M)^I
  let D := 16*M*W
  let C := gainCost D W W
  have hb : W + 32*C ≤ M^E := hE M hM
  have hc : 0 < C := by unfold C gainCost D W; positivity
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hu : 16*(C:ℝ)*ε ≤ 1 := by
    have h : 16*C ≤ M^E := by omega
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h : 16*(C:ℝ) ≤ (M:ℝ)^E) he.le).trans hs
  obtain ⟨H,hH,hH',hh'⟩ := precision hc he hu
  obtain ⟨A,ha,ha',hm⟩ := hh.multiples hl (by omega) (by omega : 0 < H) hH'
  have hA : 0 < A.card := Nat.pos_of_mul_pos_left (by omega : 0 < (16*M)*A.card)
  have hi (i : ℕ) (hi : i ∈ A) : Bound L j W (i*part d j f x) := by
    rw [← part_multiple]
    exact hI (16*M) L (by omega) (show W ≤ L by omega) _ (span_multiple hf i) (hm i hi) x hx j hj hj'
  obtain ⟨q,hq,hq',A',ha'',ha₁,hi'⟩ := common _ hA (by unfold W; positivity) hi
  refine (tight_gain (x := part d j f x) (D := D) (by unfold D W; positivity)
    hj (show C ≤ L by omega) hH hh' hq hq' (ha''.trans ha) ?_ ?_).mono (by omega) he.le
  · unfold D
    rw [mul_assoc]
    exact ha'.trans (Nat.mul_le_mul_left _ ha₁)
  intro i ha₂
  rw [mul_left_comm]
  exact hi' i ha₂

end SarnakK.PrimeTransfer.MarkWave.Weyl
