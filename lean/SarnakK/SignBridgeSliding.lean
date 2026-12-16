module

public import SarnakK.SignBridgeReal
public import SarnakK.SignBridgePatch
public import SarnakK.RaisingBridgeSliding

/-!
# Dilation of a frozen mesh on a sliding cube

The weight frozen at each address is incorporated by patching.
No regularity of the dictionary at tile boundaries is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke PrimeClasses

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}
    {k h N P : ℕ} {L Y C δ M : ℝ}

def readRow (e : Coordinates K) (h : ℕ) (p y : 𝓞 K) :
    (𝓞 K → ℂ) →ₗ[ℝ] (↥(cube e h) → ℂ) where
  toFun X i := X (p*(y+i.val))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def slidingCost (e : Coordinates K) (M L : ℝ) :=
  ((tiles e (M+1)).card : ℝ) * (2*L)^dK + 1

theorem frozen_row (G : AnnulusGrid e L Y N C δ)
    (model : CutModel e S) (hl : 0 < L) (hM : 0 ≤ M) (p y : 𝓞 K)
    (hd : ∀ v : ↥(cube e h), p*v.val ∈ centredBox e (M*N))
    {X : 𝓞 K → ℂ} (hX : X ∈ cutMesh e S k L Y N) :
    WaveCost (realWaves (cube e h) (clipped S (k+2*dK))) (slidingCost e M L)
      (fun i => read (freezer e N Y) X (p*(y+i))) := by
  let A (n : 𝓞 K) := freezer e N Y n • X n
  let F (i : 𝓞 K) := A (p*(y+i))
  have hc (B : 𝓞 K → ℂ) (hB : B ∈ cutMesh e S k L Y N) :
      WaveCost (cutWords e S (k+2*dK) h) ((tiles e (M+1)).card : ℝ) (readRow e h p y B) := by
    change WaveCost _ _ (fun i : ↥(cube e h) => B (p*(y+i.val)))
    simp only [mul_add]
    exact sliding_cut_cost model.affine G.side hM (p*y) p hd hB
  have hb : WaveCost (cutMesh e S k L Y N) ((2*L)^dK) A := freezer_cost G hl hX
  have he := realize_cut_cost model (F := F) (h := h) (k := k+2*dK)
    (hb.map (readRow e h p y) (Nat.cast_nonneg _) hc)
  simpa only [read,F,A,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,slidingCost] using he

theorem sliding_diameter (e : Coordinates K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {N P h : ℕ}, 0 < P → P*h ≤ N → ∀ Q : BallSupply K,
      ∀ p ∈ Q.T P, ∀ v : ↥(cube e h), p*v.val ∈ centredBox e (M*N) := by
  obtain ⟨M,hM,hd⟩ := dilation_diameter e
  refine ⟨M,hM,?_⟩
  intro N P h hp hn Q p hp' v
  have ha : p ∈ annulus K 2 (P:ℝ) := mem_annulus.mpr (scaled_arch_bounds hp (Q.scaled _ _ hp'))
  have hh := hd (N := P*h) rfl p ha v
  apply (mem_centredBox _ _ _).mpr
  exact fun i => ((mem_centredBox _ _ _).mp hh i).trans
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hM.le))

end SarnakK.WeightedDescent.Harmonic
