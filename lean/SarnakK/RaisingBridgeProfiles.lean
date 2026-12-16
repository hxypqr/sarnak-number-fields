module

public import SarnakK.RaisingBridgeDyadic

/-!
# Tracking the archimedean shape of a terminal prime cell

One profile records the norm of the cell centre at each infinite
place. Multiplication uses the powers of the same profile at every
level. Consequently the loss in width depends on the diameter of
the cell, even when its centre is far from the scalar identity.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Frequency
local notation "V" => mixedEmbedding.mixedSpace K

def WithinProfile (r : InfinitePlace K → ℝ) (W X : ℝ) (x : 𝓞 K) : Prop :=
  ∀ φ : K →+* ℂ, let Z := r (InfinitePlace.mk φ)*X
                 Z/W ≤ ‖φ (x : K)‖ ∧ ‖φ (x : K)‖ ≤ W*Z

def ProfileBound (r : InfinitePlace K → ℝ) (R : ℝ) : Prop :=
  ∀ v, R⁻¹ ≤ r v ∧ r v ≤ R

theorem place_norm_le (v : InfinitePlace K) (x : V) :
    mixedEmbedding.normAtPlace v x ≤ ‖x‖ := by
  rw [mixedEmbedding.normAtPlace,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk]
  split
  · exact (norm_le_pi_norm _ _).trans (norm_fst_le _)
  exact (norm_le_pi_norm _ _).trans (norm_snd_le _)

theorem place_norm_shift (v : InfinitePlace K) (x y : V) :
    mixedEmbedding.normAtPlace v x ≤ mixedEmbedding.normAtPlace v y + dist x y := by
  rw [dist_eq_norm]
  have h := mixedEmbedding.normAtPlace_add_le v y (x-y)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add_right (place_norm_le _ _) _)

theorem place_norm_scaled {n : ℕ} (hn : 0 < n) (p : 𝓞 K) (φ : K →+* ℂ) :
    mixedEmbedding.normAtPlace (InfinitePlace.mk φ) ((n:ℝ)⁻¹ • arch K p) =
      ‖φ (p : K)‖ / n := by
  have hn' : 0 < (n:ℝ) := by positivity
  change mixedEmbedding.normAtPlace _ ((n:ℝ)⁻¹ • mixedEmbedding K (p : K)) = _
  rw [mixedEmbedding.normAtPlace_smul,abs_of_pos (inv_pos.mpr hn'),
    mixedEmbedding.normAtPlace_apply,InfinitePlace.apply,div_eq_inv_mul]

theorem profile_at_margin (A : BallSupply K) {a : ℝ} (ha : 1 < a) :
    ∀ {i : ℕ} {c : ℝ} {P : Finset (𝓞 K)}, A.Cell i ((a-1)/2) c P →
      ∃ r : InfinitePlace K → ℝ, ProfileBound r 2 ∧
        ∀ p ∈ P, WithinProfile r a (2^i : ℕ) p := by
  intro i c P hcell
  obtain ⟨z,hz,hclose⟩ := hcell.2.2.2
  let r (v : InfinitePlace K) := mixedEmbedding.normAtPlace v z
  have hb : ProfileBound r 2 := by
    intro v
    obtain ⟨hl,hu⟩ := A.inside hz v
    exact ⟨by simpa only [one_div] using hl.le,hu.le⟩
  refine ⟨r,hb,?_⟩
  intro p hp φ
  let n := ((2^i : ℕ) : ℝ)
  let u := n⁻¹ • arch K p
  let v := InfinitePlace.mk φ
  have h : dist u z < (a-1)/2 := hclose p hp
  have hl : 1/2 ≤ mixedEmbedding.normAtPlace v u := (A.scaled _ p (hcell.1 hp) v).1.le
  have hr : 1/2 ≤ r v := by simpa only [one_div] using (hb v).1
  have hs : r v ≤ a * mixedEmbedding.normAtPlace v u := by
    have ht := place_norm_shift v z u
    rw [dist_comm] at ht
    unfold r
    linarith only [ht,h,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha.le)]
  have ht : mixedEmbedding.normAtPlace v u ≤ a * r v := by
    have ht := place_norm_shift v u z
    change mixedEmbedding.normAtPlace v u ≤ r v + dist u z at ht
    linarith only [ht,h,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ha.le)]
  have hn : 0 < n := by unfold n; positivity
  have he : mixedEmbedding.normAtPlace v u = ‖φ (p:K)‖ / n :=
    place_norm_scaled (by positivity) _ _
  rw [he] at ht hs
  change (r v * n / a ≤ ‖φ (p : K)‖) ∧ ‖φ (p : K)‖ ≤ a * (r v * n)
  rw [div_le_iff₀ (zero_lt_one.trans ha),← mul_assoc a (r v)]
  rw [← mul_div_assoc,le_div_iff₀ hn,mul_comm a] at hs
  exact ⟨hs,(div_le_iff₀ hn).mp ht⟩

theorem profile_of_cell (A : BallSupply K) {a : ℝ} (ha : 1 < a) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ {i : ℕ} {c : ℝ} {P : Finset (𝓞 K)}, A.Cell i ξ c P →
      ∃ r : InfinitePlace K → ℝ, ProfileBound r 2 ∧
        ∀ p ∈ P, WithinProfile r a (2^i : ℕ) p :=
  ⟨(a-1)/2,by linarith,profile_at_margin A ha⟩


end SarnakK.PrimeTransfer
