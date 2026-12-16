module

public import SarnakK.CharBridgeLocal

/-! # Compact annuli and normalized embeddings -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

def mixedBand (K : Type) [Field K] [NumberField K] (L : ℝ) :
    Set (mixedEmbedding.mixedSpace K) :=
  {z | ∀ v, mixedEmbedding.normAtPlace v z ∈ Icc L⁻¹ L}

theorem isClosed_mixedBand (K : Type) [Field K] [NumberField K] (L : ℝ) :
    IsClosed (mixedBand K L) := by
  rw [mixedBand,ofPred_forall]
  exact isClosed_iInter fun v =>
    isClosed_Icc.preimage (mixedEmbedding.continuous_normAtPlace v)

theorem isCompact_mixedBand (K : Type) [Field K] [NumberField K] (L : ℝ) :
    IsCompact (mixedBand K L) := by
  refine (isCompact_closedBall (0:mixedEmbedding.mixedSpace K) L).of_isClosed_subset (isClosed_mixedBand K L)
    (fun z hz => ?_)
  rw [Metric.mem_closedBall,dist_zero_right,mixedEmbedding.norm_eq_sup'_normAtPlace]
  exact Finset.sup'_le _ _ fun v _ => (hz v).2

theorem mixedBand_norm {L : ℝ} (hL : 0 < L) {z : V} (hz : z ∈ mixedBand K L) :
    mixedEmbedding.norm z ∈ Icc (L⁻¹ ^ dK) (L ^ dK) := by
  rw [mixedEmbedding.norm_apply,← InfinitePlace.sum_mult_eq (K:=K),
    ← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ =>
      pow_le_pow_left₀ (by positivity) (hz v).1 _,
    Finset.prod_le_prod₀ (fun v _ => pow_nonneg
      ((inv_pos.mpr hL).le.trans (hz v).1) _) fun v _ =>
      pow_le_pow_left₀ ((inv_pos.mpr hL).le.trans (hz v).1) (hz v).2 _⟩

theorem mixedBand_iff_annulus {L Y : ℝ} (hY : 0 < Y) {m : 𝓞 K} :
    Y⁻¹ • arch K m ∈ mixedBand K L ↔ m ∈ annulus K L Y := by
  have hc (v : InfinitePlace K) :
      mixedEmbedding.normAtPlace v (Y⁻¹ • arch K m) ∈ Icc L⁻¹ L ↔
        Y / L ≤ v (m:K) ∧ v (m:K) ≤ L * Y := by
    rw [mixedEmbedding.normAtPlace_smul,abs_of_pos (inv_pos.mpr hY),
      show mixedEmbedding.normAtPlace v (arch K m) = v (m:K) from
        mixedEmbedding.normAtPlace_apply v (m:K),
      ← div_eq_inv_mul,mem_Icc,le_div_iff₀ hY,div_le_iff₀ hY,mul_comm,div_eq_mul_inv]
  rw [mem_annulus]
  refine ⟨fun h φ => (hc (InfinitePlace.mk φ)).mp (h _),fun h v => (hc v).mpr ?_⟩
  rw [← InfinitePlace.norm_embedding_eq]
  exact h _

end SarnakK.PrimeTransfer
