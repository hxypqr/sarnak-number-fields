module

public import SarnakK.HeckeBridgeLevels
public import SarnakK.HeckeBridgeSize
public import SarnakK.RaisingBridgeFamily

/-!
# From rounded lifts on biased cells to separated-test sparsity

The final atom tolerance and the moment tolerance are fixed after
the cost and energy bounds. The cardinality threshold required by
the raising argument holds simultaneously on all selected cells.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open Filter NumberField PrimeTransfer Amplification
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "Test" => (𝓞 K → ℂ)

theorem wave_tolerances {J : ℕ} {B R u G : ℝ} (d : Parameters J B R u)
    (hB : 0 < B) (hR : 0 < R) (C : ℝ) (hG : 0 ≤ G) :
    ∃ v e : ℝ, 0 < v ∧ waveBudget C (d.δ ^ 2) R⁻¹ d.N * v < B * (d.δ ^ 2 / 2) ^ J ∧
      0 < e ∧ e ≤ 1 ∧ 5 * (4 * e * G + 4 * e) ≤ (d.t * d.δ ^ 2 / 100) ^ 2 := by
  have ht := d.t_pos
  have hδ := d.δ_pos
  have hcost : 0 < waveBudget C (d.δ ^ 2) R⁻¹ d.N := by
    unfold waveBudget
    positivity
  obtain ⟨v,hv,hv'⟩ := exists_between (by positivity :
    0 < B * (d.δ ^ 2 / 2)^J / waveBudget C (d.δ ^ 2) R⁻¹ d.N)
  obtain ⟨e,he,he'⟩ := exists_between (by positivity :
    0 < min 1 ((d.t * d.δ ^ 2 / 100)^2 / (20 * (G+1))))
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he'
  refine ⟨v,e,hv,(mul_comm _ _).trans_lt ((lt_div_iff₀ hcost).mp hv'),
    he,he₁.le,?_⟩
  linarith only [(lt_div_iff₀ (by positivity : 0 < 20 * (G+1))).mp he₂]

/-- One dictionary for every allowed input. The bottom support and
terminal cancellation are required only of individual atoms. -/
def WaveWitness {J : ℕ} {B R u : ℝ} (d : Parameters J B R u)
    (P S : Finset (𝓞 K)) (I : Finset ℕ) (Q : ℕ → Finset (𝓞 K))
    (F : Test) (C G v e : ℝ) : Prop :=
  ∃ W : WaveTower P J (2 * (d.N + J)) C, F ∈ W.U 0 1 ∧
    (∀ X ∈ W.U (2 * (d.N + J)) 0, ∀ x ∉ S, X x = 0) ∧
    (∀ X ∈ W.U (2 * (d.N + J)) J, ∀ i ∈ I, |totalPair P (Q i) J X| ≤ v) ∧
    ∀ n < d.N + J, ∀ j, 0 < j → j < J → ∀ X : Test,
      WaveCost (W.U (2*n) j) (waveBudget C (d.δ ^ 2) R⁻¹ n) X →
      (Function.support X).Finite → testEnergy X ≤ 1 →
      ∃ Y : Test, WaveCost (W.U (2*n+1) (j+1)) (C * waveBudget C (d.δ ^ 2) R⁻¹ n) Y ∧
        Nonempty (RoundedLift P X Y e G)

def BallSupply.WaveCells (e : Coordinates K) (tests : ℕ → Set Test) : Prop :=
  ∀ m : ℕ, ∀ L : ℝ, 1 < L → ∀ (H : ℕ → ℕ) (X : ℕ → ℝ),
    Tendsto H atTop atTop → Tendsto X atTop atTop → Subpower H X →
    ∀ D : ℕ, 1 < D → ∀ M R u : ℝ, 0 < M → 0 < R → 0 < u →
    ∃ J : ℕ, 2 ≤ J ∧ ∀ d : Parameters J (2 * (M+1)) R u,
    ∃ k g : ℕ, 1 ≤ k ∧ 1 ≤ g ∧ ∃ ξ : ℝ, 0 < ξ ∧ ∀ c : ℝ, 0 < c →
    ∃ C G : ℝ, 0 ≤ C ∧ 0 ≤ G ∧ ∀ v τ : ℝ, 0 < v → 0 < τ →
    ∀ᶠ j in atTop, ∀ a : ℕ, 2 ^ (k * D * (D * a)) ≤ H j →
      H j < 2 ^ (k * D * (D * (a + 1))) →
      let b := g * (D * a)
      ∀ i ∈ Finset.Ico a (D * a), ∀ F : Test,
        (∀ n, ‖F n‖ ≤ 1) → (∀ n ∉ annulus K (2 * L) (X j), F n = 0) →
        testEnergy F ≤ R ^ 2 → LocalPieces e (tests m) (H j) F →
        ∀ P, A.Cell i ξ c P → u < totalPair P (dyadicRange A.T D b) 1 F →
        WaveWitness d P (annulus K (4 * L) (X j / ((2^i : ℕ) : ℝ)))
          (Finset.Ico b (D * b)) (fun r => A.T (2^r)) F C G v τ

set_option maxHeartbeats 1300000 in
theorem BallSupply.levels_of_waves (e : Coordinates K)
    {tests : ℕ → Set Test} (hw : A.WaveCells e tests) : A.CellLevels e tests := by
  intro m L hL H X hh hx hs D hD M R u hM hR hu
  have hB : 0 < 2 * (M+1) := by positivity
  obtain ⟨J,hJ,hdata⟩ := hw m L hL H X hh hx hs D hD M R u hM hR hu
  obtain ⟨d⟩ := parameters_exist hJ hB hR hu
  obtain ⟨k,g,hk,hg,ξ,hξ,hcells⟩ := hdata d
  refine ⟨J,hJ,d,k,g,hk,hg,ξ,hξ,fun c hc => ?_⟩
  obtain ⟨C,G,hC,hG,hfamily⟩ := hcells c hc
  obtain ⟨v,τ,hv,hv',hτ,hτ',herr⟩ := wave_tolerances d hB hR C hG
  obtain ⟨N,hN⟩ := eventually_atTop.1 (A.cell_card_threshold hc hτ G 0)
  filter_upwards [hfamily v τ hv hτ,hh.eventually (eventually_ge_atTop
    (2 ^ (k * D * (D * N))))] with j hW hH
  intro a hlo hhi b i hi F hF hout hen hloc P hP hbig
  have ha : N ≤ a := by
    by_contra! hn
    have hh' := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
      (Nat.mul_le_mul_left (k * D) (Nat.mul_le_mul_left D (show a+1 ≤ N from hn)))
    exact hhi.not_ge (hh'.trans hH)
  have hcard := hN i (ha.trans (Finset.mem_Ico.mp hi).1) ξ P hP
  rw [pow_zero,mul_one] at hcard
  obtain ⟨W,hstart,hbot,htop,hlift⟩ :=
    hW a hlo hhi i hi F hF hout hen hloc P hP hbig
  exact family_of_lifts (d := d) (b := R⁻¹) hP.2.1 hP.prime hP.inj hP.comparable
    hC hR le_rfl W hstart hbot hv.le hv' htop hτ.le hτ' hG hcard herr hlift

theorem both_of_waves_and_rows {W : ℕ → Set (ℤ → ℂ)}
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hs : MitsuiBalls K)
    (hu : Hypothesis K → ∃ B : BallSupply K, ∀ e : Coordinates K,
      B.WaveCells e (pulledTests e W))
    (hp : Hypothesis K → PredictedRows K W) : Theorem12 K ∧ Theorem11 K := by
  refine both_of_cells_and_rows hi hs ?_ hp
  intro hK
  obtain ⟨B,hB⟩ := hu hK
  exact ⟨B,fun e => B.levels_of_waves e (hB e)⟩

end SarnakK.Hecke
