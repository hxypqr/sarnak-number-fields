module

public import SarnakK.SeedDomain

/-!
# Packing both the seed sites and the enlarged query cube
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw PrimeTransfer Metric MeasureTheory
variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {T : ℕ → ℝ} {U : Ultrafilter ℕ}
    {W : EntropyWindow e T U} {m : ℕ} {R : ℝ}
local notation "dK" => Module.finrank ℚ K
local notation "X" => (Fin (Module.finrank ℚ K) → ℝ)

theorem diameter_raw {I : Type} (v : I → 𝓞 K) {B : ℝ} (h : ∀ i, ‖rawTime e (v i)‖ ≤ B) :
    ∀ i j t, |(e (v i - v j) t : ℝ)| ≤ 2*B := by
  intro i j t
  change ‖rawTime e (v i-v j) t‖ ≤ _
  apply (norm_le_pi_norm (rawTime e (v i-v j)) t).trans
  rw [map_sub]
  exact (norm_sub_le _ _).trans (by linarith only [h i,h j])

theorem packing_supply (e : Coordinates K) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
      ∀ {T : ℕ → ℝ} {U : Ultrafilter ℕ} {W : EntropyWindow e T U} {R : ℝ},
      InitialShape W m R →
        rowPacking W.site (D*(normScale K m:ℝ)^2) ∧
        rowPacking (fun k : ↥(querySites e m) => k.val) (D*(normScale K m:ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := ideal_rows e
  refine ⟨C*6^dK,by positivity,?_⟩
  have ht : Tendsto (fun m : ℕ => (radius m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp radius_tendsto
  have ht' : Tendsto (fun m : ℕ => (2:ℝ)*(3*(radius m:ℝ)^2)) atTop atTop :=
    (((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht).const_mul_atTop
      (by norm_num : (0:ℝ)<3)).const_mul_atTop (by norm_num)
  filter_upwards [ht'.eventually h] with m hm
  intro T U W R hs
  have hd : C*6^dK*(normScale K m:ℝ)^2 = C*(2*(3*(radius m:ℝ)^2))^dK := by
    rw [← radius_real_pow,← pow_mul,Nat.mul_comm dK 2,pow_mul,mul_assoc,← mul_pow]
    congr 2
    ring
  rw [hd]
  exact ⟨hm _ W.injective (diameter_raw _ fun i => (hs.site_bound i).trans
    (by linarith only [sq_nonneg (radius m:ℝ)])),
    hm _ Subtype.val_injective (diameter_raw _ (querySites_bound e m))⟩

end SarnakK.Seed
