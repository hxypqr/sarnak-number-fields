module

public import SarnakK.HeckeBridgeCalibrationGrowth
public import SarnakK.HeckeBridgeRealBounds

/-!
# Accumulated bias and cut complexity of calibrated sequences

The bound on an individual pullback cost may depend exponentially on
a power of the current state. No bound on the length of the sequence
is used in the comparison.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField PrimeTransfer
open scoped Classical

def biasIndex (R : ℕ) (δ : ℝ) := max R ⌈δ⁻¹⌉₊

theorem biasIndex_bound (R : ℕ) (δ : ℝ) : δ⁻¹ ≤ (biasIndex R δ:ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

variable {δ M T c : ℝ} {a R m : ℕ}

theorem biasIndex_step (hδ : 0 < δ) (hM : 0 < M)
    (hR : 64 ≤ R) (h₁ : M ≤ R) (hm : m ≤ (biasIndex R δ)^6)
    (hc : 0 ≤ c) (hcost : c ≤ (2:ℝ)^((biasIndex R δ)^a)) :
    biasIndex R (min (δ/2) (jumpBias δ M c m)) ≤ 2^((biasIndex R δ)^(a+10)) := by
  let n := biasIndex R δ
  have hn : R ≤ n := le_max_left _ _
  have hn' := hR.trans hn
  have h₂ : 2*n ≤ 2^n := by
    have := sixteen_le_pow (show 8 ≤ n by omega)
    omega
  have h₃ : n ≤ n^(a+10) := Nat.le_self_pow (by omega) _
  have h₄ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h₃
  have h₅ := biasIndex_bound R δ
  change max _ _ ≤ (2:ℕ)^(n^(a+10))
  refine max_le ((hn.trans Nat.lt_two_pow_self.le).trans h₄) (Nat.ceil_le.mpr ?_)
  rcases min_choice (δ/2) (jumpBias δ M c m) with he|he
  · rw [he,inv_div,div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0:ℝ) ≤ 2)).trans
      (by exact_mod_cast h₂.trans h₄)
  rw [he,Nat.cast_pow,Nat.cast_ofNat]
  exact jumpBias_bound hM hn' (h₁.trans (Nat.cast_le.mpr hn)) hδ h₅ hm hc hcost

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
  {S : Set (𝓞 K → ℂ)} {L : ℝ} {A : BallSupply K}

structure MeshSequence.Calibrated (q : MeshSequence A e S L δ) (M T : ℝ) (R a : ℕ) : Prop where
  energy : 0 < M
  initial : 0 ≤ T
  large : 64 ≤ R
  first : M ≤ R
  second : T ≤ R
  count : ∀ j, (q.p j).steps = jumpCount (q.v j) M T
  bias : ∀ j, (q.p j).bias = jumpBias (q.v j) M (q.s j).c (q.p j).steps
  cost : ∀ j, (q.s j).c ≤ (2:ℝ)^((biasIndex R (q.v j))^a)

namespace MeshSequence.Calibrated

variable {q : MeshSequence A e S L δ}

theorem steps (b : q.Calibrated M T R a) (j : ℕ) :
    (q.p j).steps ≤ (biasIndex R (q.v j))^6 := by
  have hn : R ≤ biasIndex R (q.v j) := le_max_left _ _
  rw [b.count]
  exact jumpCount_bound b.energy b.initial (b.large.trans hn)
    (b.first.trans (Nat.cast_le.mpr hn)) (b.second.trans (Nat.cast_le.mpr hn))
    (q.pos j) (biasIndex_bound R _)

theorem index (b : q.Calibrated M T R a) :
    TowerBound (fun j => biasIndex R (q.v j)) := by
  apply TowerBound.of_growth (r := a+10) (by omega)
  · intro j
    exact (by have := b.large; omega : 1 ≤ R).trans (le_max_left _ _)
  intro j
  rw [q.next,b.bias]
  exact biasIndex_step (q.pos j) b.energy b.large b.first (b.steps j) (q.s j).cost (b.cost j)

theorem bounded (b : q.Calibrated M T R a)
    (hN : TowerBound q.N) (hw : TowerBound (fun j => (q.p j).width)) : q.Bounded :=
  ⟨hN,hw,(b.index.pow 6).mono b.steps,⟨_,b.index,fun j => biasIndex_bound R (q.v j)⟩⟩

end MeshSequence.Calibrated

end SarnakK.Hecke
