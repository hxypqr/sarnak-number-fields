module

public import SarnakK.SignBridgeGlobalLine
public import SarnakK.SignBridgeFirstMoment

/-!
# Tower bounds for the short line and pattern cutoffs
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {K : Type} [Field K] [NumberField K]

variable {e : Coordinates K} {C s : ℕ} {u : ℕ → ℕ} {η : ℕ → ℝ}

theorem inverse_demand {a L : ℝ} (ha : 1 ≤ a) (hL : 0 < L)
    (hu : TowerBound u) (hη : RealTowerBound (fun n => (η n)⁻¹)) (he : ∀ n, 0 < η n) :
    RealTowerBound (fun n =>
      ((4 * demand (a * u n) L (η n) (u n : ℝ)⁻¹)⁻¹)⁻¹) := by
  simp only [inv_inv,demand]
  have hc := zero_lt_one.trans_le ha
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 3/2)
  refine RealTowerBound.mul (.const _) (.mul (.mul (.mul (.mul (.const _)
    (.mul (.const _) hu.real ?_) ?_) (.const _) ?_) hη ?_) hu.real ?_) ?_
  all_goals intro n; have := he n; positivity

theorem estimates_of_patterns (h : ShortPatterns e) (hs : 0 < s) (hC : 1 ≤ C)
    {k R : ℕ → ℕ} (hr : TowerBound R) (hr' : ∀ n, 0 < R n) (hk : ∀ n, s*k n ≤ R n)
    {ε : ℕ → ℝ} (he : RealTowerBound (fun n => (ε n)⁻¹)) (he' : ∀ n, 0 < ε n) :
    ∃ (T : ℕ → ℕ) (H : ℕ → ℝ), TowerBound T ∧ RealTowerBound H ∧ (∀ n, 0 < H n) ∧
      ∀ n i, T n ≤ i →
        Estimates e (primeBox e C (2^i)) (2*(R n*2^i)) (2^i) (s*k n) s (ε n) (H n) := by
  obtain ⟨T,H,hT,hH,hH',ht⟩ := h s hs C (by exact_mod_cast hC)
    (fun n => 2*R n) ((TowerBound.const 2).mul hr)
    (fun n => by have := hr' n; positivity) ε he he'
  refine ⟨T,H,hT,hH,hH',?_⟩
  intro n i hi c hin hc hc' f hf hz
  have hc'' (ω) := (hc' ω).trans ((hk n).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
  have hb := ht n i hi c hin hc hc''
  rw [mul_assoc] at hb
  simpa only [weighted,one_smul,pattern,primeBox] using hb f hf hz

theorem select_scale {D : ℝ} (hD : 0 < D) (hs : 0 < s) (hC : 1 ≤ C)
    {ε : ℕ → ℝ} (he : RealTowerBound (fun n => (ε n)⁻¹)) (he' : ∀ n, 0 < ε n) :
    ∃ k R : ℕ → ℕ, TowerBound k ∧ TowerBound R ∧
      (∀ n, 0 < k n) ∧ (∀ n, 0 < R n) ∧
      (∀ n, 4^s*D ≤ ε n*k n) ∧ (∀ n, 4*(s*k n)*C ≤ R n) ∧ (∀ n, s*k n ≤ R n) := by
  obtain ⟨k,hk,hkp,hk'⟩ := threshold_choice (RealTowerBound.const (4^s*D))
    he (fun _ => by positivity) he'
  refine ⟨k,fun n => 4*(s*k n)*C,hk,
    ((TowerBound.const 4).mul ((TowerBound.const s).mul hk)).mul (.const C),
    hkp,fun n => ?_,hk',fun _ => le_rfl,fun n => ?_⟩
  · have := hkp n; positivity
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (Nat.le_mul_of_pos_right _ hC)

end SarnakK.PrimeTransfer.MarkWave.Short
