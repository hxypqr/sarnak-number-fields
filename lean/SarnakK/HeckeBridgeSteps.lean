module

public import SarnakK.HeckeBridgeThree
public import SarnakK.HeckeBridgeJumpConstants

/-!
# A jump between the lower windows with both late ranges fixed

The output tolerance is positive and independent of the choice of
test, the positions of the late marks, the bands, and the annulus sizes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "Test" => (𝓞 K → ℂ)

theorem BallSupply.range_fourth (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℝ in atTop,
      ∀ D t u : ℕ, A.LateRanges D t u → normCeiling K (D*u)^4 ≤ X →
      harmonicMoment (annulus K L X)
        (level (dyadicRange A.T D t) (orderedMass (dyadicRange A.T D u) 1) 1) ≤ M := by
  obtain ⟨M,hM,hf⟩ := two_band_annulus e hL
  refine ⟨M,hM,?_⟩
  filter_upwards [hf] with X hX
  intro D t u hLate hceil
  obtain ⟨hD,hu,hm,hm'⟩ := hLate
  have htu := (Nat.le_mul_of_pos_left t hD.le).trans hu
  have hd : Disjoint (Finset.Ico t (D*t)) (Finset.Ico u (D*u)) :=
    Finset.disjoint_left.mpr fun _ hi hi' =>
      (Finset.mem_Ico.mp hi).2.not_ge (hu.trans (Finset.mem_Ico.mp hi').1)
  exact hX (one_le_normCeiling K _) hceil _ _
    (dyadic_prime A.T A.bounds _) (dyadic_prime A.T A.bounds _)
    (dyadic_injOn A.T A.inj A.bounds _) (dyadic_injOn A.T A.inj A.bounds _)
    (dyadic_ideal_disjoint A.T A.inj A.bounds _ _ hd)
    (A.range_ceiling (D := D) htu) (A.range_ceiling (D := D) (t := u) le_rfl)
    hm hm'

def BallSupply.LiftPass (B B' : Set Test) (i ℓ m : ℕ) (c G e : ℝ) : Prop :=
  ∃ E : Set Test,
    (∀ p ∈ A.T (2^i), ∀ X ∈ E, WaveCost B c (primePull p X)) ∧
    (∀ p ∈ A.T (2^(i-ℓ)), ∀ X ∈ E, WaveCost B' c (primePull p X)) ∧
    ∀ n < m, ∀ X : Test, WaveCost B (residualCost c 1 n) X →
      (Function.support X).Finite →
      ∃ Y : Test, WaveCost E (c * residualCost c 1 n) Y ∧
        Nonempty (RoundedLift (A.T (2^i)) X Y e G)

/-- Descent layers may use wider support at each return to the initial
side. All these atoms still lie in a common book W for mark removal. -/
def BallSupply.LayerPass (B W B' : Set Test) (i ℓ m : ℕ) (c G e : ℝ) : Prop :=
  ∃ D E : ℕ → Set Test, B ⊆ D 0 ∧ (∀ n ≤ m, D n ⊆ W) ∧
    (∀ n < m, D n ⊆ D (n+1)) ∧
    (∀ n < m, ∀ p ∈ A.T (2^i), ∀ X ∈ E n, WaveCost (D (n+1)) c (primePull p X)) ∧
    (∀ n < m, ∀ p ∈ A.T (2^(i-ℓ)), ∀ X ∈ E n, WaveCost B' c (primePull p X)) ∧
    ∀ n < m, ∀ X : Test, WaveCost (D n) (residualCost c 1 n) X →
      (Function.support X).Finite →
      ∃ Y : Test, WaveCost (E n) (c * residualCost c 1 n) Y ∧
        Nonempty (RoundedLift (A.T (2^i)) X Y e G)

theorem BallSupply.LiftPass.layer {A : BallSupply K} {B B' : Set Test}
    {i ℓ m : ℕ} {c G e : ℝ} (h : A.LiftPass B B' i ℓ m c G e) :
    A.LayerPass B B B' i ℓ m c G e := by
  obtain ⟨E,hp,hp',hl⟩ := h
  exact ⟨fun _ => B,fun _ => E,Set.Subset.rfl,fun _ _ => Set.Subset.rfl,
    fun _ _ => Set.Subset.rfl,fun _ _ => hp,fun _ _ => hp',hl⟩

theorem signed_atom (P Q : Finset (𝓞 K)) (B : Set Test) (hneg : ∀ X ∈ B, -X ∈ B)
    {v r a : ℝ} (hv : 0 ≤ v) (ha : a * v ≤ r)
    (hf : ∀ X ∈ B, (Function.support X).Finite)
    {X : Test} (hx : WaveCost B a X) (h : r < totalPair P Q 1 X) :
    ∃ Y ∈ B, v < totalPair P Q 1 Y := by
  by_contra! hb
  refine h.not_ge ((le_abs_self _).trans ((wave_terminal P Q 1 hx hf hv ?_).trans ha))
  intro Y hy
  have hn := hb _ (hneg Y hy)
  have hs : totalPair P Q 1 (-Y) = -totalPair P Q 1 Y := by
    simpa using totalPair_scale P Q 1 Y (-1)
  rw [hs] at hn
  exact abs_le.mpr ⟨by linarith only [hn],hb Y hy⟩

def BallSupply.LayerTransfer (H : BallSupply K) (L δ : ℝ) {M T c G : ℝ}
    (d : JumpParameters δ M T c G) (Y η : ℝ) (D₀ N : ℕ) : Prop :=
    ∀ D n b ℓ t u : ℕ, A.LateRanges D t u → N ≤ n → D₀*n ≤ b → 2*ℓ ≤ n → b ≤ t →
    ∀ X Z : ℝ, X ≤ Z → Y ≤ X / ((2^b : ℕ) : ℝ) →
    normCeiling K (D*u)^4 ≤ X / ((2^b : ℕ) : ℝ) →
    ∀ B W B' : Set Test, H.Dictionary (annulus K (2*L) X) (Finset.Ico (n-ℓ) b) W η →
      H.Dictionary (annulus K (2*L) Z) (Finset.Ico (n-ℓ) b) B' η →
    (∀ W ∈ B', -W ∈ B') → (∀ i ∈ Finset.Ico n b, H.LayerPass B W B' i ℓ d.m c G d.e) →
    let P := dyadicRange A.T D t
    let Q := dyadicRange A.T D u
    ∀ F ∈ B, δ ≤ totalPair P Q 1 F → ∃ W ∈ B', d.v < totalPair P Q 1 W

def BallSupply.LiftThreshold (H : BallSupply K) (e G : ℝ) (N : ℕ) : Prop :=
  ∀ i : ℕ, N ≤ i → (H.T (2^i)).Nonempty ∧
    (∀ p ∈ H.T (2^i), ∀ q ∈ H.T (2^i), OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p) ∧
    2 * G^2 ≤ e * ((H.T (2^i)).card : ℝ)

set_option maxHeartbeats 2600000 in
theorem BallSupply.layer_constants (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∃ M T Y₁ : ℝ, 0 < M ∧ 0 ≤ T ∧ ∀ δ : ℝ, 0 < δ →
    ∀ H : BallSupply K, ∀ c G : ℝ, 0 ≤ c → 0 ≤ G →
    ∀ d : JumpParameters δ M T c G, ∀ {D₂ N₂ N₃ : ℕ} {Y₂ η : ℝ},
    A.ThreeRemoval H (2*L) d.v Y₂ η D₂ N₂ → H.LiftThreshold d.e G N₃ →
    A.LayerTransfer H L δ d (max 1 (max Y₁ Y₂)) η D₂ (max N₂ (2*N₃)) := by
  have h₂ : 1 < 2*L := by linarith
  obtain ⟨T,_,hbound⟩ := annulus_harmonic_bound e h₂
  obtain ⟨M,hM,hf⟩ := A.range_fourth e (L := 4*L) (by linarith)
  obtain ⟨Y₁,hY₁⟩ := eventually_atTop.1 (hbound.and hf)
  refine ⟨M,T^2,Y₁,hM,sq_nonneg T,?_⟩
  intro δ hδ H c G hc hG d D₂ N₂ N₃ Y₂ η hrem hN₃
  let Y := max 1 (max Y₁ Y₂)
  have hY : 0 < Y := zero_lt_one.trans_le (le_max_left _ _)
  intro D n b ℓ t u hLate hn hb hℓ ht X Z hZ hX hceil B W B' hB hB' hneg hlift P Q F hF hlarge
  have hN := (le_max_left _ _).trans hn
  have hN' := (le_max_right _ _).trans hn
  have hpos : 0 < X := by
    simpa only [zero_mul] using (lt_div_iff₀ (by positivity : 0 < ((2^b : ℕ) : ℝ))).mp
      (hY.trans_le hX)
  have hle : X / ((2^b : ℕ) : ℝ) ≤ X := div_le_self hpos.le
    (by exact_mod_cast (show 1 ≤ (2:ℕ)^b from one_le_pow₀ (by decide)))
  have h₁ : Y₁ ≤ X / ((2^b : ℕ) : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have h₂' : Y₂ ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hX.trans hle))
  obtain ⟨i,hi,hr,hr',hr''⟩ := hrem D n b ℓ t u hLate hN hb
    hℓ ht X Z h₂' (h₂'.trans hZ) (hceil.trans hle) (hceil.trans (hle.trans hZ)) W B' hB hB'
  obtain ⟨hni,hib⟩ := Finset.mem_Ico.mp hi
  have hlow : X / ((2^b : ℕ) : ℝ) ≤ X / ((2^i : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hpos.le (by positivity)
      (Nat.cast_le.mpr (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hib.le))
  have hm := (hY₁ _ (h₁.trans hlow)).2 D t u hLate (hceil.trans hlow)
  obtain ⟨R,J,hstart,hsub,hinc,hpull,hpull',hl⟩ := hlift i hi
  have hF' := hstart hF
  have hFW := hsub 0 (Nat.zero_le _) hF'
  have hen : testEnergy F ≤ T^2 := (energy_on_window F _ (hB.out F hFW) (hB.unit F hFW)).trans
    (hY₁ X (h₁.trans hle)).1
  obtain ⟨hi₁,hsize,hcard⟩ := hN₃ i (by omega)
  have hi₂ := (hN₃ (i-ℓ) (by omega)).1
  obtain ⟨Z',hZ',hpair⟩ := wave_layered_jump (R := R) (J := J)
    (U := H.T (2^i)) (V := H.T (2^(i-ℓ)))
    (fun p hp => (H.bounds _ p hp).1) (fun p hp => (H.bounds _ p hp).1)
    hi₁ hi₂ (H.inj _) hsize hδ hM d.εpos.le d.small d.drop d.budget
    d.epos.le d.unit hG hcard d.lift hc zero_le_one d.vpos.le d.cost hsub hinc (.atom hF')
    (show 3*δ/4 ≤ totalPair P Q 1 F by linarith only [hlarge,hδ]) (hen.trans_lt d.steps)
    hB.finite hB'.finite hr hr' hr''
    (fun W hw => dyadic_lower_support H.T H.scaled (by positivity : 0 < (2:ℕ)^i)
      (zero_lt_one.trans hL) W (hB.out W hw))
    hm hpull hpull' (fun k hk W hW hfin _ => hl k hk W hW hfin)
  exact signed_atom P Q B' hneg d.vpos.le d.cost hB'.finite hZ' hpair

set_option maxHeartbeats 2600000 in
theorem BallSupply.layer_step_parameters (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∃ M T : ℝ, 0 < M ∧ 0 ≤ T ∧ ∀ δ : ℝ, 0 < δ →
    ∀ H : BallSupply K, H.r ≤ A.r → ∀ c G : ℝ, 0 ≤ c → 0 ≤ G →
    ∀ d : JumpParameters δ M T c G, ∃ D₀ N : ℕ, 1 < D₀ ∧ ∃ Y η : ℝ, 0 < Y ∧ 0 < η ∧
    ∀ D n b ℓ t u : ℕ, A.LateRanges D t u → N ≤ n → D₀*n ≤ b → 2*ℓ ≤ n → b ≤ t →
    ∀ X Z : ℝ, X ≤ Z → Y ≤ X / ((2^b : ℕ) : ℝ) →
    normCeiling K (D*u)^4 ≤ X / ((2^b : ℕ) : ℝ) →
    ∀ B W B' : Set Test, H.Dictionary (annulus K (2*L) X) (Finset.Ico (n-ℓ) b) W η →
      H.Dictionary (annulus K (2*L) Z) (Finset.Ico (n-ℓ) b) B' η →
    (∀ W ∈ B', -W ∈ B') → (∀ i ∈ Finset.Ico n b, H.LayerPass B W B' i ℓ d.m c G d.e) →
    let P := dyadicRange A.T D t
    let Q := dyadicRange A.T D u
    ∀ F ∈ B, δ ≤ totalPair P Q 1 F → ∃ W ∈ B', d.v < totalPair P Q 1 W := by
  obtain ⟨M,T,Y₁,hM,hT,hstep⟩ := A.layer_constants e hL
  refine ⟨M,T,hM,hT,?_⟩
  intro δ hδ H hradius c G hc hG d
  obtain ⟨D₂,N₂,hD₂,Y₂,η,hη,hrem⟩ := A.remove_three H hradius e
    (show 1 < 2*L by linarith) d.vpos
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.1 (H.full_threshold d.epos G)
  exact ⟨D₂,max N₂ (2*N₃),hD₂,max 1 (max Y₁ Y₂),η,zero_lt_one.trans_le (le_max_left _ _),hη,
    hstep δ hδ H c G hc hG d (D₂ := D₂) (N₂ := N₂) (N₃ := N₃)
      (Y₂ := Y₂) (η := η) hrem hN₃⟩

theorem BallSupply.layer_step (e : Coordinates K) {L δ : ℝ}
    (hL : 1 < L) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ H : BallSupply K, H.r ≤ A.r → ∀ c G : ℝ, 0 ≤ c → 0 ≤ G →
    ∃ D₀ N : ℕ, 1 < D₀ ∧ ∃ Y η r v : ℝ, 0 < Y ∧ 0 < η ∧ 0 < r ∧ 0 < v ∧
    ∀ D n b ℓ t u : ℕ, A.LateRanges D t u → N ≤ n → D₀*n ≤ b → 2*ℓ ≤ n → b ≤ t →
    ∀ X Z : ℝ, X ≤ Z → Y ≤ X / ((2^b : ℕ) : ℝ) →
    normCeiling K (D*u)^4 ≤ X / ((2^b : ℕ) : ℝ) →
    ∀ B W B' : Set Test, H.Dictionary (annulus K (2*L) X) (Finset.Ico (n-ℓ) b) W η →
      H.Dictionary (annulus K (2*L) Z) (Finset.Ico (n-ℓ) b) B' η →
    (∀ W ∈ B', -W ∈ B') → (∀ i ∈ Finset.Ico n b, H.LayerPass B W B' i ℓ m c G r) →
    let P := dyadicRange A.T D t
    let Q := dyadicRange A.T D u
    ∀ F ∈ B, δ ≤ totalPair P Q 1 F → ∃ W ∈ B', v < totalPair P Q 1 W := by
  obtain ⟨M,T,hM,hT,hstep⟩ := A.layer_step_parameters e hL
  obtain ⟨m,hm⟩ := jump_parameters_uniform hδ hM hT
  refine ⟨m,?_⟩
  intro H hradius c G hc hG
  obtain ⟨d,rfl⟩ := hm c G hG
  obtain ⟨D,N,hD,Y,η,hY,hη,h⟩ := hstep δ hδ H hradius c G hc hG d
  exact ⟨D,N,hD,Y,η,d.e,d.v,hY,hη,d.epos,d.vpos,h⟩

set_option maxHeartbeats 2600000 in
theorem BallSupply.jump_step (H : BallSupply K) (hradius : H.r ≤ A.r)
    (e : Coordinates K) {L δ c G : ℝ}
    (hL : 1 < L) (hδ : 0 < δ) (hc : 0 ≤ c) (hG : 0 ≤ G) :
    ∃ D₀ N m : ℕ, 1 < D₀ ∧ ∃ Y η r v : ℝ, 0 < Y ∧ 0 < η ∧ 0 < r ∧ 0 < v ∧
    ∀ D n b ℓ t u : ℕ, A.LateRanges D t u → N ≤ n → D₀*n ≤ b → 2*ℓ ≤ n → b ≤ t →
    ∀ X Z : ℝ, X ≤ Z → Y ≤ X / ((2^b : ℕ) : ℝ) →
    normCeiling K (D*u)^4 ≤ X / ((2^b : ℕ) : ℝ) →
    ∀ B B' : Set Test, H.Dictionary (annulus K (2*L) X) (Finset.Ico (n-ℓ) b) B η →
      H.Dictionary (annulus K (2*L) Z) (Finset.Ico (n-ℓ) b) B' η →
    (∀ W ∈ B', -W ∈ B') → (∀ i ∈ Finset.Ico n b, H.LiftPass B B' i ℓ m c G r) →
    let P := dyadicRange A.T D t
    let Q := dyadicRange A.T D u
    ∀ F ∈ B, δ ≤ totalPair P Q 1 F → ∃ W ∈ B', v < totalPair P Q 1 W := by
  obtain ⟨m,hm⟩ := A.layer_step e hL hδ
  obtain ⟨D₀,N,hD,Y,η,r,v,hY,hη,hr,hv,h⟩ := hm H hradius c G hc hG
  refine ⟨D₀,N,m,hD,Y,η,r,v,hY,hη,hr,hv,?_⟩
  intro D n b ℓ t u hl hn hb hℓ ht X Z hZ hX hceil B B' hB hB' hneg hlift
  exact h D n b ℓ t u hl hn hb hℓ ht X Z hZ hX hceil B B B' hB hB' hneg
    (fun i hi => (hlift i hi).layer)

end SarnakK.Hecke

