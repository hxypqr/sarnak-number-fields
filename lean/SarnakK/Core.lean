module

public import SarnakK.Transfer
public import SarnakK.PeriodicShifts
public import SarnakK.Unweight

/-!
# One unweighted family suffices for the full arithmetic conclusion

This is an all-orders argument. It doubles the number of shifts when
removing the periodic weight. The separate fixed-order reduction in
Transfer.lean retains the original order by keeping the multiplier.
-/

@[expose] public section
namespace SarnakK
open Filter Topology MeasureTheory
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
variable (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))

theorem shifts_of_even (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (h : EvenCorrelations (region e Ω) (fun R => R ^ Module.finrank ℚ K)
      (weight .liouville)) {ι : Type} (s : Finset ι) (hs : s.Nonempty) :
    ShiftFamily e Ω s := by
  intro d hd c hc
  let u (n : 𝓞 K) := ∏ i ∈ s, weight .liouville (n + d i)
  have hu (n : 𝓞 K) : |u n| ≤ 1 := by
    rw [show u n = ∏ i ∈ s, weight .liouville (n + d i) by rfl, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_weight_le_one _ _)
  exact periodic_average (regular_region e Ω hΩ hb) u hu (disjoint_shift_blocks h s hs d hd) c hc

/-- Exact equivalence for one fixed Jordan set. Rescaling the real
cutoff in the dilation step does not change the region's shape. -/
theorem affine_iff_even_liouville (hΩ : Bornology.IsBounded Ω)
    (hb : volume (frontier Ω) = 0) :
    AffineChowla (region e Ω) (fun R => R ^ Module.finrank ℚ K) ↔
      EvenCorrelations (region e Ω) (fun R => R ^ Module.finrank ℚ K)
        (weight .liouville) := by
  constructor
  · exact fun h => h.even_correlations .liouville
  · intro h ι s hs
    exact mixed_of_shifts e Ω hΩ s hs (shifts_of_even e Ω hΩ hb h s hs)

def EvenLiouville (e : Coordinates K) : Prop :=
  ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω →
    volume (frontier Ω) = 0 →
    EvenCorrelations (region e Ω) (fun R => R ^ Module.finrank ℚ K) (weight .liouville)

theorem ordinary_iff_even : OrdinaryChowla e ↔ EvenLiouville e :=
  ⟨fun h U hU hb => (affine_iff_even_liouville e U hU hb).mp (h U hU hb),
   fun h U hU hb => (affine_iff_even_liouville e U hU hb).mpr (h U hU hb)⟩

theorem sarnak_of_even_liouville (h : EvenLiouville e) : UniformSarnak e :=
  chowla_implies_sarnak e ((ordinary_iff_even e).mpr h)

/-- A weaker recovery input suffices for both main theorems. -/
def EvenRecovery (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ e : Coordinates K, LocalUniformity e → EvenLiouville e

theorem evenRecovery_of_recovery (h : RecoveryTarget K) : EvenRecovery K :=
  fun E hu => (ordinary_iff_even E).mp (ordinary_of_local h hu)

/-- Both manuscript assertions from short-box decay and the unweighted
even Liouville recovery problem. No mixed-weight recovery is assumed. -/
theorem both_of_even_recovery (hshort : ShortBoxTarget K) (hrec : EvenRecovery K) :
    Theorem12 K ∧ Theorem11 K := by
  have h : Theorem12 K := fun hK E => (ordinary_iff_even E).mpr
    (hrec E (localUniformity_of_shortBoxInput (hshort hK E)))
  exact ⟨h, theorem11_of_theorem12 h⟩

end SarnakK
