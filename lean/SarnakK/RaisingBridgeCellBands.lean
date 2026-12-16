module

public import SarnakK.RaisingBridgeDyadic

/-!
# Prime-band data for arbitrary selected cells

The mass product bound passes from the full window to every cell.
The lower reciprocal mass in the definition of a cell supplies the
factor needed for the maximal weight, uniformly over its position.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

theorem all_cell_bands (A : BallSupply K) :
    ∀ᶠ i : ℕ in atTop, ∀ {c : ℝ}, 0 < c → ∀ {ξ Y : ℝ} {P : Finset (𝓞 K)} {h : ℕ},
      A.Cell i ξ c P → (∃ m : ℕ, h = 2^m) → gridRadius K i ≤ Y →
      PrimeBand P i h 2 (2/(c*(3/4))) Y := by
  filter_upwards [A.dyadic_away,A.mass_product_bound] with i ha hm
  intro c hc ξ Y P h hcell hh hY
  refine ⟨hcell.2.1,hcell.prime,hcell.inj,hcell.comparable,?_,?_,?_,?_⟩
  · intro p hp
    exact mem_annulus.mpr (scaled_arch_bounds (by positivity) (A.scaled _ p (hcell.1 hp)))
  · have hn : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hcell.2.1)
    rw [div_le_div_iff₀ hn (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
      le_div_iff₀ (by positivity),Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm i,pow_mul]
    linarith only [hcell.card_lower]
  · obtain ⟨m,rfl⟩ := hh
    intro d
    rw [← pow_add]
    exact ha _ _ (hcell.1 d.property)
  refine le_trans ?_ (hm Y hY)
  rw [Finset.prod_coe_sort P OrdinaryLaw.mass,Finset.prod_coe_sort (A.T (2^i)) OrdinaryLaw.mass]
  refine Finset.prod_le_prod_of_subset_of_one_le₀ hcell.1
    (fun p _ => Nat.cast_nonneg _) ?_
  intro p hp _
  have h₁ := OrdinaryLaw.mass_pos (prime_sign (A.bounds _ p hp).1).1
  unfold OrdinaryLaw.mass at h₁ ⊢
  exact_mod_cast (Nat.cast_pos.mp h₁)

theorem cell_bands (A : BallSupply K) {c : ℝ} (hc : 0 < c) :
    ∃ V : ℝ, 0 < V ∧ ∀ᶠ i : ℕ in atTop, ∀ {ξ Y : ℝ} {P : Finset (𝓞 K)} {h : ℕ},
      A.Cell i ξ c P → (∃ m : ℕ, h = 2^m) → gridRadius K i ≤ Y →
      PrimeBand P i h 2 V Y := by
  refine ⟨2/(c*(3/4)),by positivity,?_⟩
  filter_upwards [all_cell_bands A] with i h using h hc

end SarnakK.PrimeTransfer
