module

public import SarnakK.HeckeBridgeObstruction
public import SarnakK.HeckeBridgeHeight

/-!
# Separated tests from a variable number of changes of length

At each sample the high marks are chosen once for the whole chain.
The last prime scale is required to be subpower, and all intermediate
centre and norm comparisons follow from its size at the initial centre.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer Amplification
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "Test" => (𝓞 K → ℂ)
local notation "dK" => Module.finrank ℚ K

def BallSupply.MovingLayerModels (e : Coordinates K) (tests : ℕ → Set Test) : Prop :=
  ∀ r : ℕ, ∀ L : ℝ, 1 < L → ∀ (H : ℕ → ℕ) (X : ℕ → ℝ),
    Tendsto H atTop atTop → Tendsto X atTop atTop → Subpower H X →
    ∀ δ : ℝ, 0 < δ → ∃ Lmax : ℝ, 1 < Lmax ∧ ∃ s : ℕ → ℝ → ℕ → JumpSource A,
    ∀ (v : ℕ → ℝ) (p : ℕ → JumpLimits), v 0 = δ → (∀ k, 0 < v k) →
    (∀ k, v (k+1) = min (v k / 2) (p k).bias) →
    ∀ M R : ℝ, 0 < M → 0 < R → ∀ D₀ : ℕ, 1 < D₀ →
    ∃ D : ℕ, D₀ ≤ D ∧ ∃ J : ℕ → ℕ, (∀ k, 2 ≤ J k) ∧
    ∀ d : ∀ k, Parameters (J k) (2*(M+1)) R (v k / 2),
    ∃ ξ : ℕ → ℝ, (∀ k, 0 < ξ k) ∧ ∀ c : ℕ → ℝ, (∀ k, 0 < c k) →
    ∃ C G : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ (∀ k, 0 ≤ G k) ∧
    ∃ t u m : ℕ → ℕ, Tendsto t atTop atTop ∧ Subpower (fun j => 2 ^ u j) X ∧
    ∀ᶠ j in atTop, D * t j ≤ u j ∧
    ∀ F : Test, (∀ x, ‖F x‖ ≤ 1) → (∀ x ∉ annulus K (2*L) (X j), F x = 0) →
    LocalPieces e (tests r) (H j) F →
    ∃ Z : ℕ → ℝ, ∃ B : ℕ → Set Test, Z 0 = X j ∧ F ∈ B 0 ∧
      (∀ k < m j, (p k).LayerAllowed (s k (v k) (p k).steps) Lmax (t j) (Z k) (Z (k+1)) (B k) (B (k+1))) ∧
      (∀ W ∈ B (m j), (∀ x, ‖W x‖ ≤ 1) ∧ (∀ x ∉ annulus K (2*Lmax) (Z (m j)), W x = 0)) ∧
      A.TerminalWaves (d (m j)) (ξ (m j)) (c (m j)) (C (m j)) (G (m j))
        Lmax (Z (m j)) D (t j) (u j) (B (m j))

set_option maxHeartbeats 2900000 in
theorem BallSupply.sparse_of_moving_layers (e : Coordinates K)
    {tests : ℕ → Set Test} (hm : A.MovingLayerModels e tests) : SparseSeparatedTests e tests := by
  intro r L hL H X hh hx hs ρ hρ
  obtain ⟨C₀,hC₀,hstart⟩ := A.start_product e hL hρ hh hx hs
  refine ⟨C₀,hC₀,?_⟩
  intro α hα
  have hl := zero_lt_one.trans hL
  let δ := ρ * α / (4 * L^dK)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨D₁,N₁,hD₁,hpack⟩ := hstart α hα
  obtain ⟨Lmax,hLmax,s,hmodels⟩ := hm r L hL H X hh hx hs δ hδ
  obtain ⟨v,p,hv₀,hv,hnext,M,R,Y,hM,hR,_,D₂,N₂,_,hchain⟩ := A.layer_chain_bound e hLmax hδ s
  obtain ⟨D,hD,J,hJ,hdata⟩ := hmodels v p hv₀ hv hnext M R hM hR (max D₁ D₂)
    (hD₁.trans_le (le_max_left _ _))
  have h₁ := (le_max_left _ _).trans hD
  have h₂ := (le_max_right _ _).trans hD
  have hp (k : ℕ) : Nonempty (Parameters (J k) (2*(M+1)) R (v k / 2)) :=
    parameters_exist (hJ k) (by positivity) hR (half_pos (hv k))
  let d (k : ℕ) := Classical.choice (hp k)
  obtain ⟨ξ,hξ,hC⟩ := hdata d
  choose c hc h using fun k => hchain k (J k) (hJ k) (d k) (ξ k) (hξ k)
  obtain ⟨C,G,hc',hg',hfinal⟩ := hC c hc
  obtain ⟨t,u,m,ht,hslow,hf⟩ := hfinal
  have hu : Tendsto u atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [ht.eventually (eventually_ge_atTop N),hf] with j hj hj'
    exact hj.trans ((Nat.le_mul_of_pos_left (t j) (hD₁.le.trans h₁)).trans hj'.1)
  filter_upwards [hpack,hf,subpower_height K hu hslow D Y,hx.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (max N₁ N₂))] with j hj hfj hy hx' ht'
  intro Z hZ hsep w hw
  by_contra! hden
  obtain ⟨F,hF,hout,hlocal,hbig⟩ := hj Z hZ hsep hden.le (tests r) w hw
  obtain ⟨htu,hj'⟩ := hfj
  obtain ⟨Z',B,hZ',hb,hstep,hunit,htop⟩ := hj' F hF hout hlocal
  have htu' := (Nat.le_mul_of_pos_left (t j) (hD₁.le.trans h₁)).trans htu
  have hX : X j / ((2^(u j) : ℕ) : ℝ) ≤ X j :=
    div_le_self hx'.le
      (by exact_mod_cast (show 1 ≤ (2:ℕ)^(u j) from one_le_pow₀ (by decide)))
  have hg := hbig D (t j) (u j) h₁ ((le_max_left _ _).trans ht') htu' (hy.2.trans hX)
  have hm' : A.LayerChainModels s v p (m j) Lmax Y (d (m j)) (ξ (m j)) (c (m j))
      (C (m j)) (G (m j)) D (t j) (u j) Z' B :=
    ⟨hstep,by rw [hZ']; exact hy.1,by rw [hZ']; exact hy.2,hunit,htop⟩
  exact (h (m j) (C (m j)) (G (m j)) (hc' _) (hg' _) D (t j) (u j) h₂ ((le_max_right _ _).trans ht') htu Z' B hm' F hb).not_ge hg

def BallSupply.MovingModels (e : Coordinates K) (tests : ℕ → Set Test) : Prop :=
  ∀ r : ℕ, ∀ L : ℝ, 1 < L → ∀ (H : ℕ → ℕ) (X : ℕ → ℝ),
    Tendsto H atTop atTop → Tendsto X atTop atTop → Subpower H X →
    ∀ δ : ℝ, 0 < δ → ∃ s : ℕ → ℝ → JumpSource A,
    ∀ (v : ℕ → ℝ) (p : ℕ → JumpLimits), v 0 = δ → (∀ k, 0 < v k) →
    (∀ k, v (k+1) = min (v k / 2) (p k).bias) →
    ∀ M R : ℝ, 0 < M → 0 < R → ∀ D₀ : ℕ, 1 < D₀ →
    ∃ D : ℕ, D₀ ≤ D ∧ ∃ J : ℕ → ℕ, (∀ k, 2 ≤ J k) ∧
    ∀ d : ∀ k, Parameters (J k) (2*(M+1)) R (v k / 2),
    ∃ ξ : ℕ → ℝ, (∀ k, 0 < ξ k) ∧ ∀ c : ℕ → ℝ, (∀ k, 0 < c k) →
    ∃ C G : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ (∀ k, 0 ≤ G k) ∧
    ∃ t u m : ℕ → ℕ, Tendsto t atTop atTop ∧ Subpower (fun j => 2 ^ u j) X ∧
    ∀ᶠ j in atTop, D * t j ≤ u j ∧
    ∀ F : Test, (∀ x, ‖F x‖ ≤ 1) → (∀ x ∉ annulus K (2*L) (X j), F x = 0) →
    LocalPieces e (tests r) (H j) F →
    ∃ Z : ℕ → ℝ, ∃ B : ℕ → Set Test, Z 0 = X j ∧ F ∈ B 0 ∧
      (∀ k < m j, (p k).Allowed (s k (v k)) L (t j) (Z k) (Z (k+1)) (B k) (B (k+1))) ∧
      (∀ W ∈ B (m j), (∀ x, ‖W x‖ ≤ 1) ∧ (∀ x ∉ annulus K (2*L) (Z (m j)), W x = 0)) ∧
      A.TerminalWaves (d (m j)) (ξ (m j)) (c (m j)) (C (m j)) (G (m j))
        L (Z (m j)) D (t j) (u j) (B (m j))

theorem BallSupply.MovingModels.layers {A : BallSupply K} {e : Coordinates K}
    {tests : ℕ → Set Test} (hm : A.MovingModels e tests) : A.MovingLayerModels e tests := by
  intro r L hL H X hh hx hs δ hδ
  obtain ⟨s,h⟩ := hm r L hL H X hh hx hs δ hδ
  refine ⟨L,hL,fun k x _ => s k x,?_⟩
  intro v p hv₀ hv hn M R hM hR D₀ hD₀
  obtain ⟨D,hD,J,hJ,hd⟩ := h v p hv₀ hv hn M R hM hR D₀ hD₀
  refine ⟨D,hD,J,hJ,?_⟩
  intro d
  obtain ⟨ξ,hξ,hc⟩ := hd d
  refine ⟨ξ,hξ,?_⟩
  intro c hc'
  obtain ⟨C,G,hC,hG,t,u,m,ht,hs',hf⟩ := hc c hc'
  refine ⟨C,G,hC,hG,t,u,m,ht,hs',?_⟩
  filter_upwards [hf] with j hj
  refine ⟨hj.1,?_⟩
  intro F hF hout hlocal
  obtain ⟨Z,B,hZ,hB,hstep,hunit,hmodel⟩ := hj.2 F hF hout hlocal
  exact ⟨Z,B,hZ,hB,fun k hk => (hstep k hk).layer,hunit,hmodel⟩

theorem BallSupply.sparse_of_moving (e : Coordinates K)
    {tests : ℕ → Set Test} (hm : A.MovingModels e tests) : SparseSeparatedTests e tests :=
  A.sparse_of_moving_layers e hm.layers

theorem both_of_moving_and_rows {W : ℕ → Set (ℤ → ℂ)}
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hs : MitsuiBalls K)
    (hu : Hypothesis K → ∃ B : BallSupply K, ∀ e : Coordinates K,
      B.MovingModels e (pulledTests e W))
    (hp : Hypothesis K → PredictedRows K W) : Theorem12 K ∧ Theorem11 K := by
  have hmain (hK : Hypothesis K) : Theorem12 K ∧ Theorem11 K := by
    obtain ⟨B,hB⟩ := hu hK
    refine both_of_sparse_and_mixtures hi ?_ (mixtures_of_predicted_rows hs.origin (hp hK))
    exact fun _ e => sparse_of_separated (B.sparse_of_moving e (hB e))
  exact ⟨fun hK => (hmain hK).1 hK,fun hK => (hmain hK).2 hK⟩

end SarnakK.Hecke
