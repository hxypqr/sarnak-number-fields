module

public import SarnakK.RaisingBridgeShort
public import SarnakK.HeckeBridgeSteps

/-!
# Assembling the returns of a length jump

Each return increases the number of cuts by four per coordinate
and multiplies the width by the sixth power of the chosen annular
factor. The two pullbacks use factorizations of the same upper mesh.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

def returnWidth (L a : ℝ) (j : ℕ) := (a^6)^j * L
def returnCuts (K : Type) [Field K] [NumberField K] (k j : ℕ) :=
  k + j * (4 * Module.finrank ℚ K)

theorem returnWidth_succ (L a : ℝ) (j : ℕ) :
    returnWidth L a (j+1) = a^3*(a^3*returnWidth L a j) := by
  unfold returnWidth
  rw [pow_succ]
  ring

theorem returnCuts_succ (K : Type) [Field K] [NumberField K] (k j : ℕ) :
    returnCuts K k (j+1) = returnCuts K k j + 2*Module.finrank ℚ K + 2*Module.finrank ℚ K := by
  unfold returnCuts
  ring

theorem returnWidth_mono {L a : ℝ} (hL : 0 < L) (ha : 1 < a) :
    Monotone (returnWidth L a) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ ha.le) h) hL.le

theorem returnWidth_large {L a : ℝ} (hL : 1 < L) (ha : 1 < a) (j : ℕ) :
    1 < returnWidth L a j :=
  hL.trans_le (le_mul_of_one_le_left (zero_lt_one.trans hL).le (one_le_pow₀ (one_le_pow₀ ha.le)))

theorem returnCuts_mono (K : Type) [Field K] [NumberField K] (k : ℕ) :
    Monotone (returnCuts K k) := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {H : BallSupply K}
    {L L' a Y c G ε : ℝ} {h i ℓ k m : ℕ}

set_option maxHeartbeats 1000000 in
theorem layer_pass_of_returns (hL : 1 < L) (ha : 1 < a) (hw : returnWidth L a m ≤ L')
    (hy : 0 < Y) (hh : 0 < h) (hi : ℓ ≤ i)
    (hs : ∀ j < m, ShortReturn e S H (returnCuts K k j) i h (returnWidth L a j)
      a Y (residualCost c 1 j) c G ε) :
    H.LayerPass (cutMesh e S k L Y h) (cutMesh e S (returnCuts K k m) L' Y h)
      (cutMesh e S (returnCuts K k m) L' Y (2^ℓ*h)) i ℓ m c G ε := by
  let D (j : ℕ) := cutMesh e S (returnCuts K k j) (returnWidth L a j) Y h
  let E (j : ℕ) := cutMesh e S (returnCuts K k j+2*dK) (a^3*returnWidth L a j) Y (2^i*h)
  have hj (j : ℕ) := zero_lt_one.trans (returnWidth_large hL ha j)
  have hw' := returnWidth_mono (zero_lt_one.trans hL) ha
  have hk := returnCuts_mono K k
  have he (j : ℕ) (hj' : j < m) {n h' : ℕ} (hn : 0 < n) (hh' : 0 < h')
      (heq : 2^i*h = n*h') (p : 𝓞 K) (hp : p ∈ H.T n) (X : 𝓞 K → ℂ) (hX : X ∈ E j) :
      WaveCost (cutMesh e S (returnCuts K k (j+1)) (returnWidth L a (j+1)) Y h')
        c (primePull p X) := by
    rw [returnWidth_succ,returnCuts_succ]
    exact (hs j hj').2 n h' hn hh' heq p hp X hX
  refine ⟨D,E,?_,?_,?_,?_,?_,?_⟩
  · simp [D,returnCuts,returnWidth]
  · intro j hj'
    exact cutMesh_mono (hj j) ((hw' hj').trans hw) hy.le (hk hj')
  · intro j _
    exact cutMesh_mono (hj j) (hw' (Nat.le_succ j)) hy.le (hk (Nat.le_succ j))
  · intro j hj' p hp X hX
    exact he j hj' (by positivity) hh rfl p hp X hX
  · intro j hj' p hp X hX
    have heq : 2^i*h = 2^(i-ℓ)*(2^ℓ*h) := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hi]
    exact (he j hj' (by positivity) (by positivity) heq p hp X hX).mono
      (cutMesh_mono (hj (j+1)) ((hw' hj').trans hw) hy.le (hk hj'))
  intro j hj' X hX _
  exact (hs j hj').1 X hX

end SarnakK.PrimeTransfer
