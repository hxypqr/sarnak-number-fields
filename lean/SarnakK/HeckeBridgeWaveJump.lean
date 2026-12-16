module

public import SarnakK.HeckeBridgeJump
public import SarnakK.RaisingBridgeFamily

/-!
# A length jump with dictionaries of finite tests

All residuals can use one short dictionary. The cost may increase by
a factor of 1+C² per step, where C is the cost of a single pull or lift.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

theorem lower_smul_test (U : Finset (𝓞 K)) (X : Test) (r : ℝ) :
    lower U (r • X) = r • lower U X := by
  funext n
  simp only [lower,Pi.smul_apply,Complex.real_smul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem wave_loss (P Q U : Finset (𝓞 K)) (hu : ∀ p ∈ U, Prime (Ideal.span {p}))
    {B : Set Test} {a v : ℝ} {A : Test}
    (h : WaveCost B a A) (hb : ∀ X ∈ B, (Function.support X).Finite) (hv : 0 ≤ v)
    (hupper : ∀ X ∈ B, |bandLoss P Q U X| ≤ v) : |bandLoss P Q U A| ≤ a * v := by
  have hscale (r : ℝ) (X : Test) : bandLoss P Q U (r • X) = r * bandLoss P Q U X := by
    rw [bandLoss,lower_smul_test,totalPair_scale,totalPair_scale,bandLoss,mul_sub]
  refine h.testing (bandLoss P Q U) hv ?_ hscale ?_ hupper
  · simpa using hscale 0 A
  · intro s t X Y hx hy
    have hX := finite_wave hx hb
    have hY := finite_wave hy hb
    unfold bandLoss
    rw [lower_sub_test,totalPair_sub _ _ _ _ _ (finite_lower U hu _ hX) (finite_lower U hu _ hY),
      totalPair_sub _ _ _ _ _ hX hY]
    ring

def residualCost (c b : ℝ) (n : ℕ) : ℝ := b * (1+c^2)^n

theorem residual_mono {c b : ℝ} (hb : 0 ≤ b) : Monotone (residualCost c b) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg c)) hij) hb

theorem residual_succ (c b : ℝ) (n : ℕ) :
    residualCost c b n + c * (c * residualCost c b n) = residualCost c b (n+1) := by
  unfold residualCost
  rw [pow_succ]
  ring

variable {P Q U V S : Finset (𝓞 K)}
    {B D E : Set (𝓞 K → ℂ)} {A : 𝓞 K → ℂ} {δ M ε v c b e G : ℝ}

theorem wave_lower_support {a : ℝ} (h : WaveCost B a A)
    (hout : ∀ X ∈ B, ∀ x ∉ S, lower U X x = 0) :
    ∀ x ∉ S, lower U A x = 0 := by
  intro x hx'
  induction h with
  | zero => simp [lower]
  | atom h => exact hout _ h x hx'
  | scale r _ ih => rw [lower_smul_test,Pi.smul_apply,ih,smul_zero]
  | sub _ _ ih ij => rw [lower_sub_test,Pi.sub_apply,ih,ij,sub_zero]
  | increase _ _ ih => exact ih

set_option maxHeartbeats 1600000 in
theorem wave_layered_jump {m : ℕ} {R J : ℕ → Set Test}
    (hu : ∀ p ∈ U, Prime (Ideal.span {p}))
    (hv : ∀ p ∈ V, Prime (Ideal.span {p}))
    (hu' : U.Nonempty) (hv' : V.Nonempty)
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑U)
    (hsize : ∀ p ∈ U, ∀ q ∈ U, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p)
    (hδ : 0 < δ) (hM : 0 < M) (hε : 0 ≤ ε)
    (he : ε ≤ δ / 4) (he' : 4 * ε ≤ (δ / 4)^2 / M)
    (hbudget : 12 * (m : ℝ) * ε ≤ δ)
    (hE : 0 ≤ e) (hE' : e ≤ 1) (hG : 0 ≤ G)
    (hcard : 2 * G^2 ≤ e * (U.card : ℝ)) (herr : 5 * (4 * e * G + 4 * e) ≤ ε)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (ht : 0 ≤ v) (hsmall : residualCost c b m * v ≤ ε)
    (hsub : ∀ n ≤ m, R n ⊆ B) (hinc : ∀ n < m, R n ⊆ R (n+1))
    (hstart : WaveCost (R 0) b A)
    (hlarge : 3 * δ / 4 ≤ totalPair P Q 1 A)
    (hsteps : testEnergy A < (m : ℝ) * ((δ / 4)^2 / M / 2))
    (hf : ∀ X ∈ B, (Function.support X).Finite)
    (hf' : ∀ X ∈ D, (Function.support X).Finite)
    (hU : ∀ X ∈ B, |bandLoss P Q U X| ≤ v)
    (hV : ∀ X ∈ B, |bandLoss P Q V X| ≤ v)
    (hU' : ∀ X ∈ D, |bandLoss P Q U X| ≤ v)
    (hout : ∀ X ∈ B, ∀ x ∉ S, lower U X x = 0)
    (hmass : harmonicMoment S (level P (orderedMass Q 1) 1) ≤ M)
    (hpull : ∀ n < m, ∀ p ∈ U, ∀ X ∈ J n, WaveCost (R (n+1)) c (primePull p X))
    (hpull' : ∀ n < m, ∀ p ∈ V, ∀ X ∈ J n, WaveCost D c (primePull p X))
    (hlift : ∀ n < m, ∀ X : Test, WaveCost (R n) (residualCost c b n) X →
      (Function.support X).Finite → δ / 2 ≤ totalPair P Q 1 X →
        ∃ Y : Test, WaveCost (J n) (c * residualCost c b n) Y ∧ Nonempty (RoundedLift U X Y e G)) :
    ∃ Y : Test, WaveCost D (residualCost c b m) Y ∧ ε < totalPair P Q 1 Y := by
  let W (n : ℕ) := {X : Test | WaveCost (R n) (residualCost c b n) X}
  let target := {Y : Test | WaveCost D (residualCost c b m) Y}
  refine length_jump (W := W) (target := target) (V := V) hu hδ hM hε he he' hbudget
    (by simpa [W,residualCost] using hstart) (finite_wave (hstart.mono (hsub 0 (Nat.zero_le m))) hf) hlarge hsteps ?_
  intro n hn X hX hx hs
  change WaveCost (R n) (residualCost c b n) X at hX
  have hm := residual_mono (c := c) hb hn.le
  have hX' := WaveCost.increase hm (hX.mono (hsub n hn.le))
  obtain ⟨Y,hY,⟨L⟩⟩ := hlift n hn X hX hx hs
  have hl := wave_lower hu' hu hY hc (hpull n hn)
  have hr := wave_lower hv' hv hY hc (hpull' n hn)
  have hcost : c * (c * residualCost c b n) ≤ residualCost c b m := by
    refine le_trans ?_ (residual_mono hb (show n+1 ≤ m from hn))
    rw [← residual_succ]
    exact le_add_of_nonneg_left hX.nonneg
  have hdiff := (hX.mono (hinc n hn)).sub hl
  rw [residual_succ] at hdiff
  refine ⟨(wave_loss P Q U hu hX' hf ht hU).trans hsmall,⟨S,wave_lower_support hX' hout,hmass⟩,
    ⟨⟨Y,L.finite,L.jump_error hu' hu hi hsize hx hE hE' hG hcard herr,
      (wave_loss P Q V hv (WaveCost.increase hcost (hl.mono (hsub (n+1) hn))) hf ht hV).trans hsmall,
      (wave_loss P Q U hu (WaveCost.increase hcost hr) hf' ht hU').trans hsmall,
      hdiff,WaveCost.increase hcost hr⟩⟩⟩

set_option maxHeartbeats 1600000 in
theorem wave_length_jump {m : ℕ}
    (hu : ∀ p ∈ U, Prime (Ideal.span {p}))
    (hv : ∀ p ∈ V, Prime (Ideal.span {p}))
    (hu' : U.Nonempty) (hv' : V.Nonempty)
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑U)
    (hsize : ∀ p ∈ U, ∀ q ∈ U, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p)
    (hδ : 0 < δ) (hM : 0 < M) (hε : 0 ≤ ε)
    (he : ε ≤ δ / 4) (he' : 4 * ε ≤ (δ / 4)^2 / M)
    (hbudget : 12 * (m : ℝ) * ε ≤ δ)
    (hE : 0 ≤ e) (hE' : e ≤ 1) (hG : 0 ≤ G)
    (hcard : 2 * G^2 ≤ e * (U.card : ℝ)) (herr : 5 * (4 * e * G + 4 * e) ≤ ε)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (ht : 0 ≤ v) (hsmall : residualCost c b m * v ≤ ε)
    (hstart : WaveCost B b A)
    (hlarge : 3 * δ / 4 ≤ totalPair P Q 1 A)
    (hsteps : testEnergy A < (m : ℝ) * ((δ / 4)^2 / M / 2))
    (hf : ∀ X ∈ B, (Function.support X).Finite)
    (hf' : ∀ X ∈ D, (Function.support X).Finite)
    (hU : ∀ X ∈ B, |bandLoss P Q U X| ≤ v)
    (hV : ∀ X ∈ B, |bandLoss P Q V X| ≤ v)
    (hU' : ∀ X ∈ D, |bandLoss P Q U X| ≤ v)
    (hout : ∀ X ∈ B, ∀ x ∉ S, lower U X x = 0)
    (hmass : harmonicMoment S (level P (orderedMass Q 1) 1) ≤ M)
    (hpull : ∀ p ∈ U, ∀ X ∈ E, WaveCost B c (primePull p X))
    (hpull' : ∀ p ∈ V, ∀ X ∈ E, WaveCost D c (primePull p X))
    (hlift : ∀ n < m, ∀ X : Test, WaveCost B (residualCost c b n) X →
      (Function.support X).Finite → δ / 2 ≤ totalPair P Q 1 X →
        ∃ Y : Test, WaveCost E (c * residualCost c b n) Y ∧ Nonempty (RoundedLift U X Y e G)) :
    ∃ Y : Test, WaveCost D (residualCost c b m) Y ∧ ε < totalPair P Q 1 Y := by
  exact wave_layered_jump (R := fun _ => B) (J := fun _ => E)
    hu hv hu' hv' hi hsize hδ hM hε he he' hbudget hE hE' hG hcard herr hc hb ht hsmall
    (fun _ _ => Set.Subset.rfl) (fun _ _ => Set.Subset.rfl) hstart hlarge hsteps
    hf hf' hU hV hU' hout hmass (fun _ _ => hpull) (fun _ _ => hpull') hlift

end SarnakK.PrimeTransfer

