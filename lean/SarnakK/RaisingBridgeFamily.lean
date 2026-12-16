module

public import SarnakK.RaisingBridgeCost
public import SarnakK.RaisingBridgeMoments
public import SarnakK.MarkedAmplification

/-!
# Building level families from wave dictionaries

At each budget increment the radius index increases by two. A lower
step uses one increment of radius and an upper step uses one increment.
Their composition in the subtraction therefore fits the same budget.
The terminal estimate is used solely on individual atoms at the largest
radius.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Amplification
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable {P : Finset (𝓞 K)}

def pullLinear (p : 𝓞 K) : Test →ₗ[ℝ] Test where
  toFun := primePull p
  map_add' A B := by
    funext n
    simp only [primePull, Pi.add_apply, neg_add]
  map_smul' r A := by
    funext n
    simp only [primePull, Pi.smul_apply, RingHom.id_apply, smul_neg]

theorem wave_lower {U V : Set Test} {a c : ℝ} {A : Test}
    (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (h : WaveCost U a A) (hc : 0 ≤ c)
    (hm : ∀ p ∈ P, ∀ X ∈ U, WaveCost V c (primePull p X)) :
    WaveCost V (c * a) (lower P A) := by
  have hs := WaveCost.weighted P (primeWeight P) (fun p => primePull p A)
    (fun p _ => primeWeight_nonneg P p)
    (fun p h' => h.map (pullLinear p) hc (hm p h'))
  rwa [primeWeight_sum hne hp, one_mul, ← lower_eq_weighted] at hs

omit [NumberField K] in
theorem finite_wave {U : Set Test} {a : ℝ} {A : Test}
    (h : WaveCost U a A) (hu : ∀ X ∈ U, (Function.support X).Finite) :
    (Function.support A).Finite := by
  induction h with
  | zero => simp
  | atom h => exact hu _ h
  | scale r _ ih => exact finite_test_scale _ ih r
  | sub _ _ ih ij => exact finite_test_sub _ _ ih ij
  | increase _ _ ih => exact ih

theorem wave_terminal (P Q : Finset (𝓞 K)) (j : ℕ) {U : Set Test} {a v : ℝ} {A : Test}
    (h : WaveCost U a A) (hu : ∀ X ∈ U, (Function.support X).Finite) (hv : 0 ≤ v)
    (hupper : ∀ X ∈ U, |totalPair P Q j X| ≤ v) : |totalPair P Q j A| ≤ a * v := by
  refine h.testing (totalPair P Q j) hv ?_ (fun r X => totalPair_scale P Q j X r) ?_ hupper
  · simpa using totalPair_scale P Q j A 0
  · intro s t X Y hx hy
    exact totalPair_sub P Q j X Y (finite_wave hx hu) (finite_wave hy hu)

/-- The index order is radius first, level second. Only a single
prime acting on one atom appears in the pullback condition. -/
structure WaveTower (P : Finset (𝓞 K)) (J H : ℕ) (c : ℝ) where
  U : ℕ → ℕ → Set Test
  mono : ∀ j, Monotone (fun n => U n j)
  finite : ∀ X ∈ U H J, (Function.support X).Finite
  pull : ∀ n < H, ∀ j < J, ∀ p ∈ P, ∀ X ∈ U n (j+1),
    WaveCost (U (n+1) j) c (primePull p X)

variable {J : ℕ} {B R u : ℝ} {d : Parameters J B R u}
    {c b : ℝ} {F : 𝓞 K → ℂ} {S : Finset (𝓞 K)} {ι : Type} {I : Finset ι}
    {Q : ι → Finset (𝓞 K)}

set_option maxHeartbeats 1400000 in
theorem family_of_lifts (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (hsize : ∀ p ∈ P, ∀ q ∈ P, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p)
    (hc : 0 ≤ c) (hr : 0 < R) (hb : R⁻¹ ≤ b)
    (W : WaveTower P J (2 * (d.N + J)) c) (hstart : F ∈ W.U 0 1)
    (hbot : ∀ A ∈ W.U (2 * (d.N + J)) 0, ∀ x ∉ S, A x = 0)
    {v : ℝ} (hv : 0 ≤ v)
    (hv' : waveBudget c (d.δ ^ 2) b d.N * v < B * (d.δ ^ 2 / 2) ^ J)
    (htop : ∀ A ∈ W.U (2 * (d.N + J)) J, ∀ i ∈ I, |totalPair P (Q i) J A| ≤ v)
    {e G : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (hG : 0 ≤ G)
    (hcard : 2 * G ^ 2 ≤ e * (P.card : ℝ))
    (herror : 5 * (4 * e * G + 4 * e) ≤ (d.t * d.δ ^ 2 / 100) ^ 2)
    (hlift : ∀ n < d.N + J, ∀ j, 0 < j → j < J → ∀ A : Test,
      WaveCost (W.U (2*n) j) (waveBudget c (d.δ ^ 2) b n) A →
      (Function.support A).Finite → testEnergy A ≤ 1 →
      ∃ C : Test, WaveCost (W.U (2*n+1) (j+1)) (c * waveBudget c (d.δ ^ 2) b n) C ∧
        Nonempty (RoundedLift P A C e G)) :
    Nonempty (LevelFamily P S I Q d F) := by
  have hb' := (inv_pos.mpr hr).le.trans hb
  have hq := sq_pos_of_pos d.δ_pos
  have hq' := pow_le_one₀ (n := 2) d.δ_pos.le d.δ_le
  let L := waveBudget c (d.δ ^ 2) b
  refine ⟨{
    W := fun n j => {A | WaveCost (W.U (2*n) j) (L n) A}
    start := ?_
    support := ?_
    terminal := ?_
    step := ?_
  }⟩
  · have hs := (WaveCost.atom hstart).scale R⁻¹
    rw [abs_of_pos (inv_pos.mpr hr), mul_one] at hs
    simpa [L, waveBudget] using hs.increase hb
  · intro n hn A hw _ _ x hx
    change WaveCost (W.U (2*n) 0) (L n) A at hw
    exact hw.vanishes fun X hX => hbot X (W.mono 0 (show 2*n ≤ 2*(d.N+J) by omega) hX) x hx
  · intro n hn A hw _ _ i hI
    change WaveCost (W.U (2*n) J) (L n) A at hw
    have h := hw.mono (W.mono J (show 2*n ≤ 2*(d.N+J) by omega))
    have hu := wave_terminal P (Q i) J h W.finite hv (fun X hX => htop X hX i hI)
    exact (le_abs_self _).trans_lt (hu.trans_lt ((mul_le_mul_of_nonneg_right
      (waveBudget_mono hq hq' hb' hn) hv).trans_lt hv'))
  · intro n hn j hj hj' A hw ha hA
    change WaveCost (W.U (2*n) j) (L n) A at hw
    obtain ⟨C,hC,⟨M⟩⟩ := hlift n hn j hj hj' A hw ha hA
    have hd := wave_lower hne hp hw hc (V := W.U (2*n+1) (j-1)) (by
      have h := W.pull (2*n) (by omega) (j-1) (by omega)
      rw [Nat.sub_add_cancel hj] at h
      exact h)
    have hl := wave_lower hne hp hC hc (W.pull (2*n+1) (by omega) j hj')
    have ht := d.t_pos
    refine ⟨⟨C,M.finite,d.t * d.δ ^ 2 / 100,by positivity,by linarith only [],
      (M.raising hne hp hi hsize ha he he' hG hcard).trans herror,?_,?_,?_⟩⟩
    · intro r h
      exact (hd.mono (W.mono (j-1) (show 2*n+1 ≤ 2*(n+1) by omega))).rescale_once hq h hb'
    · intro r h
      exact (hC.mono (W.mono (j+1) (show 2*n+1 ≤ 2*(n+1) by omega))).rescale_once hq h hb'
    · intro r h
      have hx := hw.mono (W.mono j (show 2*n ≤ 2*(n+1) by omega))
      have hy := hl.mono (W.mono j (show 2*n+1+1 ≤ 2*(n+1) by omega))
      exact hx.rescale_sub hy hq h ht.le (d.t_le.trans (by norm_num))

end SarnakK.PrimeTransfer
