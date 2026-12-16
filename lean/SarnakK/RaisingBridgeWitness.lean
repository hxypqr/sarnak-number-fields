module

public import SarnakK.RaisingBridgeWindows
public import SarnakK.HeckeBridgeWaves

/-!
# Wave witnesses from finite samples and a dictionary approximation

The sampling input records row observations with frozen weights.
There is no condition on the energy of the lowered input, the pairing
with the lowered approximation or any of the three amplification
directions. Atom windows control all support and sup norm bounds.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Amplification
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable {P : Finset (𝓞 K)} {U V T : Set (𝓞 K → ℂ)} {a H M e : ℝ}

structure WaveSample {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (E : LiftExperiment ι κ ν) (P : Finset (𝓞 K)) (U : Set Test)
    {V : Set Test} {M : ℝ} (W : AtomWindow V M) (A : Test) (a H e : ℝ) where
  D : Test
  C : Test
  X : 𝓞 K → Test
  r : ℝ
  g : ℝ
  z : ℝ
  rounded : WaveCost U a D
  output : WaveCost V H C
  error : ∀ x, ‖D x - A x‖ ≤ r
  small : (r * M)^2 ≤ e^2
  bounded : ∀ p ∈ P, ∀ x, ‖X p x‖ ≤ H
  supported : ∀ p ∈ P, ∀ x ∉ W.sites, X p x = 0
  smoothing : harmonicMoment W.sites (C - ∑ p ∈ P, primeWeight P p • X p) ≤ e^2
  bounds : PairBounds E
  nonneg : 0 ≤ g
  single : z + g * E.singleLoss ≤ e
  pair : z + g * E.pairLoss ≤ e
  first : SingleSample E g z (testCross (averagePush P D) C)
    (testCross (∑ p ∈ P, primeWeight P p • X p) C)
  marked : SingleSample E g z (testCross C (orderedMass P 1 * C)) (testEnergy C)
  comparison : ∃ f : ι → ℝ, (∀ i, |f i| ≤ g * E.overlap i) ∧
    |distinctCross P (fun p => primePush p D) - ∑ i, E.pairs i * f i| +
    |distinctCross P X - ∑ i, E.auxPairs i * f i| + 2 / (P.card : ℝ) * (H * M)^2 ≤ z

set_option maxHeartbeats 900000 in
theorem WaveSample.lift {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {E : LiftExperiment ι κ ν} {W : AtomWindow V M} {A : Test}
    (D : WaveSample E P U W A a H e) (hne : P.Nonempty)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hsize : ∀ p ∈ P, ∀ q ∈ P, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p)
    (S : AtomWindow U M) (L : AtomWindow T M) {c G : ℝ}
    (hh : ∀ p ∈ P, ∀ F ∈ U, WaveCost T c (primePull p F))
    (hA : WaveCost U a A) (ha : a ≤ H) (hg : (H * M)^2 ≤ G^2) :
    Nonempty (RoundedLift P A D.C e G) := by
  have hf (p : 𝓞 K) (h : p ∈ P) : (Function.support (D.X p)).Finite := by
    apply W.sites.finite_toSet.subset
    exact fun x hx => Classical.byContradiction fun hn => hx (D.supported p h x hn)
  obtain ⟨f,hf',hpair⟩ := D.comparison
  have hD : (Function.support D.D).Finite := by
    apply S.sites.finite_toSet.subset
    exact fun x hx => Classical.byContradiction fun hn => hx (S.support D.rounded x hn)
  have haux (p : 𝓞 K) (h : p ∈ P) :=
    testEnergy_window (D.supported p h) (D.bounded p h) W.mass
  exact lift_of_experiment L.mass S.mass W.mass (S.pull_sites L hh)
    (S.support hA) (S.support D.rounded) (W.support D.output) (W.average_support D.supported)
    D.error D.small (fun x => (S.sup D.rounded x).trans ha) (W.sup D.output) hg D.smoothing
    D.bounds D.nonneg D.single D.pair D.first D.marked
    (pairSample_of_distinct hne hp hsize hD hf haux hf' hpair)

set_option maxHeartbeats 1100000 in
theorem waveWitness_of_sampling {J : ℕ} {B R u c v : ℝ} (d : Parameters J B R u)
    {S : Finset (𝓞 K)} {I : Finset ℕ} {Q : ℕ → Finset (𝓞 K)} {F : Test}
    (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hsize : ∀ p ∈ P, ∀ q ∈ P, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p)
    (hc : 1 ≤ c) (hR : 0 < R) (hM : 0 ≤ M)
    (W : WaveTower P J (2 * (d.N + J)) c) (hstart : F ∈ W.U 0 1)
    (hbot : ∀ A ∈ W.U (2 * (d.N + J)) 0, ∀ x ∉ S, A x = 0)
    (htop : ∀ A ∈ W.U (2 * (d.N + J)) J, ∀ i ∈ I, |totalPair P (Q i) J A| ≤ v)
    (hwin : ∀ n ≤ 2 * (d.N + J), ∀ j ≤ J, Nonempty (AtomWindow (W.U n j) M))
    (hs : ∀ n < d.N + J, ∀ j, 0 < j → j < J → ∀ A : Test,
      WaveCost (W.U (2*n) j) (waveBudget c (d.δ ^ 2) R⁻¹ n) A →
      (Function.support A).Finite → testEnergy A ≤ 1 →
      ∀ V : AtomWindow (W.U (2*n+1) (j+1)) M,
      ∃ ι κ ν : Type, ∃ (_ : Fintype ι) (_ : Fintype κ) (_ : Fintype ν),
        ∃ E : LiftExperiment ι κ ν,
          Nonempty (WaveSample E P (W.U (2*n) j) V A (waveBudget c (d.δ ^ 2) R⁻¹ n)
            (c * waveBudget c (d.δ ^ 2) R⁻¹ n) e)) :
    Hecke.WaveWitness d P S I Q F c (c * waveBudget c (d.δ ^ 2) R⁻¹ (d.N+J) * M) v e := by
  refine ⟨W,hstart,hbot,htop,?_⟩
  intro n hn j hj hj' A hA hf he
  obtain ⟨L⟩ := hwin (2*n+1) (by omega) (j-1) (by omega)
  obtain ⟨U⟩ := hwin (2*n) (by omega) j hj'.le
  obtain ⟨V⟩ := hwin (2*n+1) (by omega) (j+1) hj'
  obtain ⟨ι,κ,ν,iι,iκ,iν,E,⟨D⟩⟩ := hs n hn j hj hj' A hA hf he V
  have h := W.pull (2*n) (by omega) (j-1) (by omega)
  rw [Nat.sub_add_cancel hj] at h
  have hc₀ := zero_le_one.trans hc
  have hq := sq_pos_of_pos d.δ_pos
  have hq' := pow_le_one₀ (n := 2) d.δ_pos.le d.δ_le
  have hb := waveBudget_mono (c := c) hq hq' (inv_pos.mpr hR).le hn.le
  refine ⟨D.C,D.output,D.lift hne hp hsize U L h hA (le_mul_of_one_le_left hA.nonneg hc) ?_⟩
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg hc₀ hA.nonneg) hM)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hc₀) hM) 2

end SarnakK.PrimeTransfer
