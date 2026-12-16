module

public import SarnakK.KaiKResidueTile

/-!
# Finite comparison of sharp and smooth weights in a coordinate cube
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw Hecke MeasureTheory ColourMatrix Frequency
open scoped Classical BigOperators ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
local notation "V" => mixedEmbedding.mixedSpace K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "Λ" => mixedEmbedding.integerLattice K
local notation "T" => Fin (Module.finrank ℚ K) → ℝ

variable {F : mixedEmbedding.mixedSpace K →L[ℝ] (Fin (Module.finrank ℚ K) → ℝ)}
  {e : Coordinates K} {u : (𝓞 K)ˣ} {a : Fin (Module.finrank ℚ K) → ℝ}
  {x : mixedEmbedding.mixedSpace K} {D b h : ℝ}

variable {l q : ℕ} {z y : 𝓞 K} {Q : ℝ}

theorem integral_support (W : C(V,ℂ)) (hW : HasCompactSupport W) (hQ : 0 < Q) (u : Rˣ) :
    Set.Finite {x : R | W (Q⁻¹ • arch K (x*u.val)) ≠ 0} := by
  let f : R → V := fun x => arch K (x*u.val)
  have hi : Function.Injective f := fun _ _ hh => mul_right_cancel₀ u.ne_zero
    (IsFractionRing.injective (𝓞 K) K (mixedEmbedding_injective K hh))
  have hc : IsCompact (tsupport W) := hW
  have hs := hc.image (show Continuous (fun x : V => Q • x) from
    (continuous_const (y := Q)).smul (show Continuous (fun x : V => x) from continuous_id))
  have hf := ZSpan.setFinite_inter (mixedEmbedding.latticeBasis K) hs.isBounded
  refine (Set.Finite.preimage hi.injOn hf).subset ?_
  intro p hp
  exact ⟨⟨Q⁻¹ • f p,subset_tsupport W hp,smul_inv_smul₀ hQ.ne' _⟩,
    (mixedEmbedding.mem_span_latticeBasis K).mpr ⟨p*u.val,rfl⟩⟩

def cell (e : Coordinates K) (z : R) (l : ℕ) := (cube e l).image (z + ·)

theorem cell_iff {x : R} : x ∈ cell e z l ↔ x-z ∈ cube e l := by
  constructor
  · intro hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    simpa using ht
  intro hx
  exact Finset.mem_image.mpr ⟨x-z,hx,by abel⟩

theorem cell_coords {x : R} (hl : 0 < l) : x ∈ cell e z l ↔
    ∀ i, (rawTime e x i - rawTime e z i)/(l:ℝ) ∈ Set.Ico (0:ℝ) 1 := by
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  rw [cell_iff,mem_cube_coords]
  apply forall_congr'
  intro i
  rw [Set.mem_Ico,← Pi.sub_apply,← map_sub,le_div_iff₀ hl',zero_mul,div_lt_iff₀ hl',one_mul]
  change (0 ≤ e (x-z) i ∧ _ ) ↔ (0 ≤ (e (x-z) i:ℝ) ∧ (e (x-z) i:ℝ) < l)
  exact_mod_cast Iff.rfl


end SarnakK.PrimeClasses.Kai.Vaughan.Residue
