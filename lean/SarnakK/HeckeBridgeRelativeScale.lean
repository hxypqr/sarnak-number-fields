module

public import SarnakK.HeckeBridgeRelativeFields
public import SarnakK.HeckeBridgeProjectedSizes

/-!
# Quantitative box control in logarithmic quotient coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X" => F.space.coord

open Transport
variable {r q W C Z N V : ℕ} {x y : 𝓞 K → B}

variable {b j l m : ℕ}

open SplitFrame

def readScale (e : Coordinates K) (s b W : ℕ) :=
  reach b s (1 + boxNat s (Module.finrank ℚ K) (componentRadius e s) * W)

def writeScale (d s b W : ℕ) := reach b s (1 + writeBound d s 1 * W)

theorem Arithmetic.read_scale (ha : F.Arithmetic) (hb : logCost s k ≤ b) (hk : k ≤ b)
    (hn : s+1 ≤ N) (hs : (F.pack N W).smooth x) :
    Fields.Small (ha.field x) N (componentRadius e s) (readScale e s b W) := by
  obtain ⟨f,hf,he,h⟩ := hs
  have hx : x ∈ S.image := ⟨f,hf,he⟩
  let r := componentRadius e s
  let H := boxNat s dK r * W
  have h₁ : BoxValues e X (r*N) (H:ℝ) f := by
    have h' := h.box (F.profile hf) hn (Nat.cast_nonneg r) (Nat.cast_nonneg _)
      (show (↑(r*N):ℝ) ≤ (r:ℝ)*N by rw [Nat.cast_mul])
    rw [← box_cast,← Nat.cast_mul] at h'
    exact h'
  intro t ht i
  have h₂ : ‖X (f t)‖ ≤ (↑(1+H):ℝ) :=
    (h₁ t (by rw [Nat.cast_mul]; exact ht)).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  obtain ⟨p,hp,_,hp'⟩ := (ha.chart.enlarge hb).forward (.inl i)
  rw [ha.field_val hx,← he,F.logPoint_map]
  change |(ha.chart.enlarge hb).X (f t) (.inl i)| ≤ _
  rw [hp',← Real.norm_eq_abs]
  have h' := polynomial_size hp (F.card.trans (hk.trans (Nat.le_add_right b b)))
    (by exact_mod_cast Nat.le_add_right 1 H) h₂
  rw [← Nat.cast_pow,← Nat.cast_mul] at h'
  exact h'

theorem Arithmetic.write_scale (ha : F.Arithmetic) (hb : logCost s k ≤ b) (hk : k ≤ b)
    {z : Fields e s F.I} (hz : Fields.Graded z F.baseWeight)
    (hs : Fields.Small z N 1 (writeBound dK s 1 * W)) :
    (F.pack N (writeScale dK s b W)).smooth (ha.raised z) := by
  refine ⟨_,ha.raised_path hz,fun _ => rfl,?_⟩
  intro t ht
  let H := writeBound dK s 1 * W
  have h₁ : ‖F.zeroExtend (z.val t)‖ ≤ (↑(1+H):ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr ?_
    rintro (i|i)
    · change ‖z.val t i‖ ≤ _
      rw [Real.norm_eq_abs]
      exact (hs _ (by rw [Nat.cast_one,one_mul]; exact ht.raw) _).trans
        (Nat.cast_le.mpr (Nat.le_add_left _ _))
    change ‖(0:ℝ)‖ ≤ _
    rw [norm_zero]
    positivity
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr (fun i => ?_)
  obtain ⟨p,hp,_,hp'⟩ := (ha.chart.enlarge hb).backward i
  rw [hp',show (ha.chart.enlarge hb).X (ha.exponential _) = F.zeroExtend (z.val t)
    from ha.log_exp _]
  have h' := polynomial_size hp (F.card.trans (hk.trans (Nat.le_add_right b b)))
    (by exact_mod_cast Nat.le_add_right 1 H) h₁
  rw [← Nat.cast_pow,← Nat.cast_mul] at h'
  exact h'

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
