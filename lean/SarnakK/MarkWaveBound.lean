module

public import SarnakK.MarkWaveCuts
public import SarnakK.MarkWaveTower

/-!
# A single scale of complexity

An upper bound for the number of cuts and both reciprocal parameters
suffices. Density and requested accuracy can be fixed to the same
reciprocal. This reduction preserves the exact growth class required
by the iteration, and introducing the tuple of witnesses only incurs
a quadratic loss.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter Hecke
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem steps_bound {τ : ℕ → ℝ} (hp : ∀ n, 0 < τ n)
    (ht : RealTowerBound (fun n => (τ n)⁻¹)) :
    TowerBound (fun n => steps (τ n)) := by
  have hh := ((RealTowerBound.const 8).mul
    (ht.pow (fun n => (inv_pos.mpr (hp n)).le) 2) (fun _ => sq_nonneg _)).add (RealTowerBound.const 2)
  obtain ⟨u,hu,h⟩ := hh
  refine hu.mono fun n => Nat.cast_le (α := ℝ) |>.mp ?_
  refine (steps_upper _).trans ?_
  rw [div_eq_mul_inv,← inv_pow]
  exact h n

def SingleBound (A : BallSupply K) (e : Coordinates K) (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ (J : ℕ) (u : ℕ → ℕ), TowerBound u → (∀ n, 0 < u n) →
    ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ n i : ℕ, T n ≤ i → ∀ j : ℕ, j ≤ J →
      ∀ k : ℕ, 2*dK ≤ k → k ≤ u n →
        ∀ {P : Finset (𝓞 K)} {ξ : ℝ} {h : ℕ}, A.Cell i ξ (u n : ℝ)⁻¹ P →
          (∃ m : ℕ, h = 2^m) → (i+1)^7 ≤ h → h ≤ (i+1)^19 →
          CutTests e S k P (towerSide i h (j+1)) (u n : ℝ)⁻¹

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}

theorem SingleBound.tower (h : SingleBound A e S) (m : CutModel e S) :
    TowerCellCutApproximation A e S := by
  intro k J hk hk' c t hc ht h₁ h₂
  obtain ⟨f,hf,hl⟩ := h₁
  obtain ⟨g,hg,hr⟩ := h₂
  let u := fun n => k n + f n + g n + 1
  have hu : TowerBound u := ((hk.add hf).add hg).add (TowerBound.const 1)
  have hpos : ∀ n, 0 < u n := fun n => Nat.succ_pos _
  obtain ⟨T,hT,hT'⟩ := h J u hu hpos
  refine ⟨T,hT,?_⟩
  intro n i hi j hj P ξ H hP hpow hL hU
  have he : (u n : ℝ)⁻¹ ≤ c n := (inv_le_comm₀
    (Nat.cast_pos.mpr (hpos n)) (hc n)).mpr ((hl n).trans (Nat.cast_le.mpr (by unfold u; omega)))
  have he' : (u n : ℝ)⁻¹ ≤ t n := (inv_le_comm₀
    (Nat.cast_pos.mpr (hpos n)) (ht n)).mpr ((hr n).trans (Nat.cast_le.mpr (by unfold u; omega)))
  have hcell : A.Cell i ξ (u n : ℝ)⁻¹ P :=
    ⟨hP.1,hP.2.1,(div_le_div_of_nonneg_right he (by positivity)).trans hP.2.2.1,hP.2.2.2⟩
  have ha := hT' n i hi j hj (k n) (hk' n) (by unfold u; omega) hcell hpow hL hU
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hL
  have hn : 0 < towerSide i H (j+1) := by unfold towerSide; positivity
  intro d hd
  obtain ⟨a,ha',bound⟩ := ha.fit m hn (by positivity) hP.2.1
    (fun p hp => (A.bounds _ p (hP.1 hp)).1) d hd
  exact ⟨a,ha',bound.trans (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg _))⟩

end SarnakK.PrimeTransfer.MarkWave
