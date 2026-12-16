module

public import SarnakK.RaisingBridgeRegionRaise
public import SarnakK.RaisingBridgeTerminalAt

/-!
# Parameters for the final clipped tower

At level j+1 the side length is (2^i)^j times the base side.
The width and the cut count depend instead on the number of
changes of direction. Level zero only imposes a support and unit
bound, so no divisibility of the base side by a prime is required.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Topology

def towerWidth (L a : ℝ) (n : ℕ) := (a^3)^n * (6*L)

def towerCuts (K : Type) [Field K] [NumberField K] (k n : ℕ) :=
  k + n * (2*Module.finrank ℚ K)

def towerSide (i h j : ℕ) := ((2:ℕ)^i)^j * h

def towerSites (r : InfinitePlace K → ℝ) (J : ℕ) (L a Y : ℝ) (n j : ℕ) :=
  shapeSet (r^j) (2^J) (towerWidth L a n) Y

def towerBase (K : Type) [Field K] [NumberField K] (i h : ℕ) (L Y : ℝ) :=
  annulus K (4*(4*L)) (h*Y/((2^i : ℕ) : ℝ))

def towerAtoms (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (r : InfinitePlace K → ℝ)
    (J i h k : ℕ) (L a Y : ℝ) (n : ℕ) : ℕ → Set (𝓞 K → ℂ)
  | 0 => {X | (∀ x ∉ towerBase K i h L Y, X x = 0) ∧ ∀ x, ‖X x‖ ≤ 1}
  | j+1 => regionCut e S (towerCuts K k n) (towerSites r J L a Y n j) (towerSide i h j)

theorem towerWidth_succ (L a : ℝ) (n : ℕ) :
    towerWidth L a (n+1) = a^3 * towerWidth L a n := by
  rw [towerWidth,towerWidth,pow_succ',mul_assoc]

theorem towerCuts_succ (K : Type) [Field K] [NumberField K] (k n : ℕ) :
    towerCuts K k (n+1) = towerCuts K k n + 2*Module.finrank ℚ K := by
  unfold towerCuts
  rw [Nat.succ_mul,add_assoc]

theorem towerSide_succ (i h j : ℕ) : towerSide i h (j+1) = 2^i*towerSide i h j := by
  rw [towerSide,towerSide,pow_succ',mul_assoc]

theorem towerWidth_mono {L a : ℝ} (hL : 1 < L) (ha : 1 < a) :
    Monotone (towerWidth L a) := fun _ _ h =>
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ ha.le) h)
    (by linarith : 0 ≤ 6*L)

theorem towerWidth_large {L a : ℝ} (hL : 1 < L) (ha : 1 < a) (n : ℕ) :
    2 ≤ towerWidth L a n := by
  refine le_trans ?_ (towerWidth_mono hL ha (Nat.zero_le n))
  simp only [towerWidth,pow_zero,one_mul]
  linarith

theorem tower_margin {L : ℝ} (hL : 1 < L) (H : ℕ) :
    ∃ a : ℝ, 1 < a ∧ ∀ n ≤ H, a*towerWidth L a n ≤ 8*L := by
  have hc : Continuous (fun a : ℝ => a*towerWidth L a H) := by unfold towerWidth; fun_prop
  have h₁ : 1*towerWidth L 1 H < 8*L := by simp [towerWidth]; linarith
  have h : ∀ᶠ a : ℝ in 𝓝[>] 1, 1 < a ∧ a*towerWidth L a H < 8*L := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hc.continuousAt.preimage_mem_nhds (gt_mem_nhds h₁))] with a ha ht
    exact ⟨ha,ht⟩
  obtain ⟨a,ha,ht⟩ := h.exists
  exact ⟨a,ha,fun n hn => (mul_le_mul_of_nonneg_left
    (towerWidth_mono hL ha hn) (zero_lt_one.trans ha).le).trans ht.le⟩

end SarnakK.PrimeTransfer
