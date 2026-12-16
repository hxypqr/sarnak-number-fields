module

public import SarnakK.MarkWaveUniform

/-!
# A quantitative reduction of the cell approximation theorem

There is no change of tower height depending on the level. A single
fixed packing threshold is enough, since every upper block is at
least as large as the prime scale.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def CellRows (A : BallSupply K) (e : Coordinates K) (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ (J : ℕ) (u : ℕ → ℕ), TowerBound u → (∀ n, 0 < u n) →
    ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ n i : ℕ, T n ≤ i → ∀ j : ℕ, j ≤ J →
      ∀ k : ℕ, 2*dK ≤ k → k ≤ u n →
        ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ},
          A.Cell i ξ (u n : ℝ)⁻¹ P → (∃ m : ℕ, h = 2^m) → (i+1)^7 ≤ h → h ≤ (i+1)^19 →
          RowTests e S k P (towerSide i h (j+1)) (u n : ℝ)⁻¹ (ratio K i) (C*u n)

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}

theorem tower_lower (i j : ℕ) {h : ℕ} (hh : 0 < h) : 2^i ≤ towerSide i h (j+1) :=
  (Nat.le_self_pow (Nat.succ_ne_zero j) _).trans (Nat.le_mul_of_pos_right _ hh)

theorem CellRows.single (h : CellRows A e S) : SingleBound A e S := by
  intro J u hu hpos
  obtain ⟨C,hC,i₀,h₀⟩ := all_rows e
  obtain ⟨T,hT,ht⟩ := h C hC J u hu hpos
  refine ⟨_,hT.maximum (TowerBound.const i₀),?_⟩
  intro n i hi j hj k hk hk' P ξ H hP hpow hL hU
  obtain ⟨hi,hi'⟩ := max_le_iff.mp hi
  obtain ⟨hR⟩ := primeAlphabetFintype hP.prime
  let _ : ∀ d, Fintype (PrimeAlphabet P d) := hR
  have hn := tower_lower i j ((by positivity : 0 < (i+1)^7).trans_le hL)
  have hd := h₀ i hi' hP (inv_pos.mpr (Nat.cast_pos.mpr (hpos n))) _ hn
  rw [inv_inv] at hd
  exact (ht n i hi j hj k hk hk' hP hpow hL hU).cuts ((by positivity : 0 < 2^i).trans_le hn) hd

theorem CellRows.tower (h : CellRows A e S) (m : CutModel e S) :
    TowerCellCutApproximation A e S := h.single.tower m

theorem CellRows.cells (h : CellRows A e S) (m : CutModel e S) :
    CellCutApproximation A e S := (h.tower m).plain

theorem short (h : ∀ H : BallSupply K, CellRows H e S) (m : CutModel e S) :
    ShortCutApproximation e S := short_of_cells fun H => (h H).cells m

end SarnakK.PrimeTransfer.MarkWave
