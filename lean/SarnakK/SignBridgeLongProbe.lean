module

public import SarnakK.SignBridgeLongDetection
public import SarnakK.TowerCosts

/-!
# A tower-bounded threshold for all noninitial layers
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology

variable {K : Type} [Field K] [NumberField K]

open DifferenceLaw

theorem long_probe (A : BallSupply K) (e : Coordinates K)
    {s : ℕ} (hs : 0 < s) {C : ℝ} (hC : 1 ≤ C)
    {u : ℕ → ℕ} (hu : TowerBound u) (hp : ∀ n, 0 < u n)
    {η : ℕ → ℝ} (hη : RealTowerBound (fun n => (η n)⁻¹)) (he : ∀ n, 0 < η n) :
    ∃ z : ℕ → ℕ, TowerBound z ∧ (∀ n, 0 < z n) ∧
    ∀ n i : ℕ, z n ≤ i →
      ∀ {S : Set (𝓞 K → ℂ)} {k : ℕ} {τ : ℝ}
        {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ}
        {W : Set (↥(cube e (2^i*h)) → ℂ)},
      A.Cell i ξ (u n : ℝ)⁻¹ P → 2^i*(i+1)^7 ≤ h →
      LocalProbe e S k P (2^i*h) s (u n : ℝ)⁻¹ (η n) →
      GlobalProbe e (2^i*h) (rank s) W (z n : ℝ)⁻¹ τ →
      DetectRows (cubeClasses e P (2^i*h)) (cutRows e S k P (2^i*h))
        W (u n : ℝ)⁻¹ τ (ratio K i) (C*u n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨B,M,hB,hM,h⟩ := long_detection A e m
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.1 h
  have hc := zero_lt_one.trans_le hC
  have ht : RealTowerBound (fun n =>
      3 * (8 * (C*u n) * B * (η n)⁻¹ * u n)^(2^cost (m+1)) * M) := by
    refine RealTowerBound.mul (RealTowerBound.mul (.const 3)
      (.pow (.mul (.mul (.mul (.mul (.const 8) (.mul (.const C) hu.real ?_) ?_)
        (.const B) ?_) hη ?_) hu.real ?_) ?_ _) ?_) (.const M) ?_
    all_goals intro n; have := he n; positivity
  obtain ⟨v,hv,htv⟩ := ht
  let z : ℕ → ℕ := fun n => max (max (u n) i₀) (v n)
  have hzu (n : ℕ) : u n ≤ z n := (le_max_left _ _).trans (le_max_left _ _)
  have hz (n : ℕ) : 0 < z n := (hp n).trans_le (hzu n)
  refine ⟨z,(hu.maximum (.const _)).maximum hv,hz,?_⟩
  intro n i hi S k τ P hP ξ h W hcell hh hl hg
  have hi' : i₀ ≤ i := ((le_max_right _ _).trans (le_max_left _ _)).trans hi
  exact hi₀ i hi' (hp n) ((hzu n).trans hi) (hz n) hi (he n)
    (by have := hp n; positivity)
    ((htv n).trans (Nat.cast_le.mpr (le_max_right _ _))) hcell hh hl hg

end SarnakK.PrimeTransfer.MarkWave
