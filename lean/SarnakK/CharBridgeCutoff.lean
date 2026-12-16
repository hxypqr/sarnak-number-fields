module

public import SarnakK.CharBridgeBand

/-! # A fixed smooth plateau for the lower product factor -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

structure LowerCutoff (K : Type) [Field K] [NumberField K] (L : ℝ) where
  W : C(mixedEmbedding.mixedSpace K, ℂ)
  smooth : ContDiff ℝ ∞ W
  bounded : ∀ x, ‖W x‖ ≤ 1
  plateau : ∀ x ∈ mixedBand K L, W x = 1
  band : Function.support W ⊆ mixedBand K (2*L)

theorem lowerCutoff_exists (K : Type) [Field K] [NumberField K]
    {L : ℝ} (hL : 0 < L) : Nonempty (LowerCutoff K L) := by
  let s : Set (mixedEmbedding.mixedSpace K) :=
    {x | ∀ v, mixedEmbedding.normAtPlace v x ∈ Ioo (2*L)⁻¹ (2*L)}
  have hs : IsOpen s := by
    unfold s
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun v =>
      isOpen_Ioo.preimage (mixedEmbedding.continuous_normAtPlace v)
  have hi : mixedBand K L ⊆ s := by
    intro x hx v
    exact ⟨lt_of_lt_of_le ((inv_lt_inv₀ (by positivity : 0 < 2*L) hL).mpr (by linarith)) (hx v).1,lt_of_le_of_lt (hx v).2 (by linarith)⟩
  obtain ⟨f,hf,hb,hsupp,hf₁⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    hs (isClosed_mixedBand K L) hi
  refine ⟨⟨⟨fun x => (f x:ℂ),Complex.continuous_ofReal.comp hf.continuous⟩,
    Complex.ofRealCLM.contDiff.comp hf,?_,?_,?_⟩⟩
  · intro x
    change ‖(f x:ℂ)‖ ≤ 1
    have h := hb (mem_range_self x)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  · intro x hx
    change (f x:ℂ) = 1
    rw [(hf₁ x).mp hx,Complex.ofReal_one]
  · intro x hx v
    have hx' : x ∈ Function.support f := by
      exact fun h => hx (show (f x:ℂ) = 0 by rw [h,Complex.ofReal_zero])
    rw [hsupp] at hx'
    exact ⟨(hx' v).1.le,(hx' v).2.le⟩

namespace LowerCutoff
variable {L : ℝ} (c : LowerCutoff K L)

theorem compact : HasCompactSupport c.W :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_mixedBand K _) c.band

theorem range_norm (hL : 0 < L) (z : V) (hz : c.W z ≠ 0) :
    mixedEmbedding.norm z ∈ Icc ((2*L)⁻¹ ^ dK) ((2*L) ^ dK) :=
  mixedBand_norm (by positivity) (c.band hz)

theorem one {Y : ℝ} (hY : 0 < Y) (m : 𝓞 K) (hm : m ∈ annulus K L Y) :
    c.W (Y⁻¹ • arch K m) = 1 :=
  c.plateau _ ((mixedBand_iff_annulus hY).mpr hm)

theorem zero {Y : ℝ} (hY : 0 < Y) (m : 𝓞 K) (hm : m ∉ annulus K (2*L) Y) :
    c.W (Y⁻¹ • arch K m) = 0 := by
  by_contra hn
  exact hm ((mixedBand_iff_annulus hY).mp (c.band hn))

end LowerCutoff
end SarnakK.PrimeTransfer
