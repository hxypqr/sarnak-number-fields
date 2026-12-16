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
  have h₂ : 1 < 2*L := by linarith
  obtain ⟨T,_,hbound⟩ := annulus_harmonic_bound e h₂
  obtain ⟨M,hM,hf⟩ := A.range_fourth e (L := 4*L) (by linarith)
  obtain ⟨Y₁,hY₁⟩ := eventually_atTop.1 (hbound.and hf)
  obtain ⟨d⟩ := jump_parameters (c := c) hδ hM (sq_nonneg T) hG
  obtain ⟨D₂,N₂,hD₂,Y₂,η,hη,hrem⟩ := A.remove_three H hradius e h₂ d.vpos
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.1 (H.full_threshold d.epos G)
  let Y := max 1 (max Y₁ Y₂)
  have hY : 0 < Y := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨D₂,max N₂ (2*N₃),d.m,hD₂,Y,η,d.e,d.v,hY,hη,d.epos,d.vpos,?_⟩
  intro D n b ℓ t u hLate hn hb hℓ ht X Z hZ hX hceil B B' hB hB' hneg hlift P Q F hF hlarge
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
    hℓ ht X Z h₂' (h₂'.trans hZ) (hceil.trans hle) (hceil.trans (hle.trans hZ)) B B' hB hB'
  obtain ⟨hni,hib⟩ := Finset.mem_Ico.mp hi
  have hlow : X / ((2^b : ℕ) : ℝ) ≤ X / ((2^i : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hpos.le (by positivity)
      (Nat.cast_le.mpr (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hib.le))
  have hm := (hY₁ _ (h₁.trans hlow)).2 D t u hLate (hceil.trans hlow)
  have hen : testEnergy F ≤ T^2 := (energy_on_window F _ (hB.out F hF) (hB.unit F hF)).trans
    (hY₁ X (h₁.trans hle)).1
  obtain ⟨hi₁,hsize,hcard⟩ := hN₃ i (by omega)
  have hi₂ := (hN₃ (i-ℓ) (by omega)).1
  obtain ⟨E,hpull,hpull',hl⟩ := hlift i hi
  obtain ⟨W,hW,hpair⟩ := wave_length_jump
    (U := H.T (2^i)) (V := H.T (2^(i-ℓ)))
    (fun p hp => (H.bounds _ p hp).1) (fun p hp => (H.bounds _ p hp).1)
    hi₁ hi₂ (H.inj _) hsize hδ hM d.εpos.le d.small d.drop d.budget
    d.epos.le d.unit hG hcard d.lift hc zero_le_one d.vpos.le d.cost (.atom hF)
    (show 3*δ/4 ≤ totalPair P Q 1 F by linarith only [hlarge,hδ]) (hen.trans_lt d.steps)
    hB.finite hB'.finite hr hr' hr''
    (fun W hw => dyadic_lower_support H.T H.scaled (by positivity : 0 < (2:ℕ)^i)
      (zero_lt_one.trans hL) W (hB.out W hw))
    hm hpull hpull' (fun k hk W hW hfin _ => hl k hk W hW hfin)
  exact signed_atom P Q B' hneg d.vpos.le d.cost hB'.finite hW hpair

end SarnakK.Hecke
