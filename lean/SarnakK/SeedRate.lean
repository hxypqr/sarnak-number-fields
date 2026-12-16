module

public import SarnakK.SeedCharge
public import SarnakK.LawEntropyRate

/-!
# The initial state satisfies the entropy rate invariant
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw

def saving (m ℓ : ℕ) := (m:ℝ)^ℓ

def seedRate (m ℓ : ℕ) := Real.log (saving m ℓ)

def wordBudget (K : Type) [Field K] [NumberField K] (m : ℕ) (S b : ℝ) :=
  (normScale K m:ℝ) * (allowance m)^4 + (⌈2*S⌉₊:ℝ)*b

variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {n R ℓ : ℕ} {α γ : ℝ} (P : Prepared a n α γ)

variable {e : Coordinates K} {T : ℕ → ℝ} {U : Ultrafilter ℕ}

theorem Prepared.eight (h : Suitable n R ℓ α) : 8 ≤ P.D.m := by
  rw [P.order]
  change 2^3 ≤ (2:ℕ)^n
  exact Nat.pow_le_pow_right (by decide) (by have := h.start; omega)

theorem Prepared.allowance_four (h : Suitable n R ℓ α) : 4 ≤ allowance P.D.m := by
  have h4 : (4:ℝ) ≤ P.D.m := by exact_mod_cast (le_trans (by decide : 4 ≤ 8) (P.eight h))
  exact h4.trans (allowance_linear _)

theorem Prepared.saving_le (h : Suitable n R ℓ α) : saving P.D.m ℓ ≤ allowance P.D.m := by
  have he := h.exponents P.order
  simp only [add_mul] at he
  exact power_allowance P.order (by have := h.start; omega) (by omega)

def sampleSize {D : ProductData K} (C : CutData D) (ℓ : ℕ) (L : ℝ) :=
  L * D.mass / C.U * sampleProb D.m ℓ

set_option maxHeartbeats 1400000 in
theorem Prepared.rate (hg : 0 < γ) (h : Suitable n R ℓ α) (hl : γ+1 ≤ ℓ)
    (hc : 3*(invNorm a * γ)⁻¹ ≤ (P.D.m:ℝ))
    (η : ProductIndex K → (𝓞 K)ˣ) (W : EntropyWindow e T U) {L b : ℝ}
    (hH : (normScale K P.D.m:ℝ)^2 ≤ Fintype.card W.V)
    (hL₀ : 0 ≤ L) (hL : 4*L ≤ (Fintype.card W.V:ℝ) * P.D.m)
    (hb₀ : 0 ≤ b) (hb : b ≤ (P.D.m:ℝ)^7) :
    let C := P.cut hg h
    let c := wordBudget K P.D.m (sampleSize C ℓ L) b
    ((C.seed η).state W c).Rate C.ceiling (seedRate P.D.m ℓ) := by
  let C := P.cut hg h
  have hM : 1 ≤ C.ceiling := P.cap_one hg h hl
  refine ⟨max_le hM le_rfl,?_⟩
  have hs : 1 ≤ saving P.D.m ℓ := one_le_pow₀ P.one
  have hb' := hb.trans (power_allowance P.order (by have := h.start; omega)
    (by have := P.valid; omega))
  have hSz : 0 ≤ sampleSize C ℓ L :=
    mul_nonneg (div_nonneg (mul_nonneg hL₀ C.μpos.le) C.pos.le) (P.sample_pos _).le
  have hcost : C.ceiling * sampleSize C ℓ L = L / (saving P.D.m ℓ)^2 := by
    rw [saving,← pow_mul,Nat.mul_comm ℓ 2]
    exact P.size_charge hg h L
  have hsmall : 4*L*b ≤ (Fintype.card W.V:ℝ) * saving P.D.m ℓ := by
    calc
      _ ≤ (Fintype.card W.V:ℝ) * P.D.m * (P.D.m:ℝ)^7 :=
        mul_le_mul hL hb hb₀ (by positivity)
      _ = (Fintype.card W.V:ℝ) * (P.D.m:ℝ)^8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one h.large) (by positivity)
  exact rounded_charge (P.allowance_four h) (allowance_norm K P.valid) hH
    (zero_le_one.trans hM) (P.cap_small hg h hc) hs (P.saving_le h) le_rfl
    (by unfold allowance; positivity) hb' hb₀ hSz hcost hsmall

end SarnakK.Seed
