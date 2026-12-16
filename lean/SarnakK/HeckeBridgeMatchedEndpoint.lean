module

public import SarnakK.HeckeBridgeMatchedEnd
public import SarnakK.HeckeBridgeHeight

/-!
# Transfer at the double-logarithmic prime scale

The number of length jumps is determined by the original cube and
the prescribed terminal exponent. A bounded choice of jump witnesses
and the terminal wave estimate on the matched height range suffice.
The two late bands stay fixed from the first jump to the last one.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer Amplification
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def BallSupply.MatchedData (A : BallSupply K) (e : Coordinates K) (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ r : ℕ, ∃ S : Set (𝓞 K → ℂ), sourceWaves K (W r) ⊆ S ∧
    (∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1) ∧ A.MatchedTerminal e S ∧
    ∀ L δ : ℝ, 1 < L → 0 < δ → ∃ q : MeshSequence A e S L δ, q.Bounded

variable {A : BallSupply K} {e : Coordinates K} {W : ℕ → Set (ℤ → ℂ)}

/-- The initial mesh may represent any test family, including clipped waves. -/
def BallSupply.CoveredData (A : BallSupply K) (e : Coordinates K)
    (tests : ℕ → Set (𝓞 K → ℂ)) : Prop :=
  ∀ r : ℕ, ∃ S : Set (𝓞 K → ℂ),
    (∀ L : ℝ, 1 < L → ∀ᶠ Y : ℝ in atTop, ∀ {p N D m t H X h ℓ},
      JumpSchedule K p N D m t H X h ℓ Y →
      ∀ F : 𝓞 K → ℂ, (∀ x ∉ annulus K (2*L) X, F x = 0) →
        LocalPieces e (tests r) H F → F ∈ meshStage e S p L Y h 0) ∧
    (∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1) ∧ A.MatchedTerminal e S ∧
    ∀ L δ : ℝ, 1 < L → 0 < δ → ∃ q : MeshSequence A e S L δ, q.Bounded

set_option maxHeartbeats 2300000 in
theorem BallSupply.CoveredData.sparse {tests : ℕ → Set (𝓞 K → ℂ)}
    (h : A.CoveredData e tests) :
    SparseSeparatedTests e tests := by
  intro r L hL H X hH hX hs ρ hρ
  obtain ⟨S,hS,hu,hm,hq⟩ := h r
  obtain ⟨C₀,hC₀,hstart⟩ := A.start_product e hL hρ hH hX hs
  refine ⟨C₀,hC₀,?_⟩
  intro α hα
  have hl := zero_lt_one.trans hL
  let δ := ρ * α / (4 * L^dK)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨q,b⟩ := hq L δ hL hδ
  obtain ⟨D₁,N₁,hD₁,hpack⟩ := hstart α hα
  obtain ⟨D₂,N₂,_,hlate⟩ := A.late_ranges
  obtain ⟨D₃,_,hend⟩ := q.terminal b hL hu hm
  let D := D₁+D₂+D₃
  have hD : 1 < D := by unfold D; omega
  obtain ⟨B,hB,U,T,hT,hterm⟩ := hend D (by unfold D; omega)
  have budget : IterationBudget q.p q.N T := iterationBudget_iff.mpr ⟨b.jumps,b.width,hT⟩
  let t (j : ℕ) := gridIndex K D (X j)
  have ht : Tendsto t atTop atTop := (gridIndex_tendsto K D).comp hX
  have hb : 1 ≤ B := hD.le.trans hB
  have ht' : Tendsto (fun j => B*t j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ hb) ht
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.1 (hS L hL)
  filter_upwards [hpack,budget.matched K hD.le hH hX,
    subpower_height K ht' (gridIndex_subpower K hX D B) D U,
    hX.eventually (eventually_ge_atTop 0),ht.eventually (eventually_ge_atTop (max N₁ N₂)),
    ht.eventually ((gridRadius_tendsto K).eventually (eventually_ge_atTop Y₀))]
    with j hj hfit hy hx hn hr
  intro Z hZ hsep w hw
  by_contra! hden
  obtain ⟨F,_,hout,hlocal,hbig⟩ := hj Z hZ hsep hden.le (tests r) w hw
  obtain ⟨m,h,ℓ,Y,s,scale,hbudget,_,_⟩ := hfit
  have hF := hY₀ Y (scale.large hD.le hr) s F hout hlocal
  have htu := Nat.mul_le_mul_right (t j) hB
  have hle : X j / ((2^(B*t j) : ℕ) : ℝ) ≤ X j := div_le_self hx
    (by exact_mod_cast (one_le_pow₀ (n := B*t j) (by decide : 1 ≤ (2:ℕ))))
  have hg := hbig D (t j) (B*t j) (by unfold D; omega)
    ((le_max_left _ _).trans hn) (Nat.le_mul_of_pos_left _ hb) (hy.2.trans hle)
  have htj := hlate D (t j) (B*t j) (by unfold D; omega) ((le_max_right _ _).trans hn) htu
  obtain ⟨hz,V,hV,hpair⟩ := q.run htj s hy.2 F hF hg
  have hh := div_le_div_of_nonneg_right hz (by positivity : 0 ≤ ((2^(B*t j) : ℕ) : ℝ))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := s.late
  exact (hterm m (t j) (hbudget m le_rfl) _ (s.dyadic m) h₁ h₂ h₃ h₄ Y scale
    (hy.1.trans hh) (hy.2.trans hh) V (meshStage_sub hL s.positive hV)).not_ge hpair

theorem BallSupply.MatchedData.sparse (h : A.MatchedData e W) :
    SparseSeparatedTests e (pulledTests e W) := by
  apply BallSupply.CoveredData.sparse (A := A)
  intro r
  obtain ⟨S,hS,hu,hm,hq⟩ := h r
  exact ⟨S,fun _ hL => mesh_start hL hS,hu,hm,hq⟩

theorem both_of_matched_and_rows
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hs : MitsuiBalls K)
    (hu : Hypothesis K → ∃ B : BallSupply K, ∀ e : Coordinates K, B.MatchedData e W)
    (hp : Hypothesis K → PredictedRows K W) : Theorem12 K ∧ Theorem11 K := by
  have hmain (hK : Hypothesis K) : Theorem12 K ∧ Theorem11 K := by
    obtain ⟨B,hB⟩ := hu hK
    refine both_of_sparse_and_mixtures hi ?_ (mixtures_of_predicted_rows hs.origin (hp hK))
    exact fun _ e => sparse_of_separated (hB e).sparse
  exact ⟨fun hK => (hmain hK).1 hK,fun hK => (hmain hK).2 hK⟩

end SarnakK.Hecke
