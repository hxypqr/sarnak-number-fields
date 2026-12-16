module

public import SarnakK.RowBridgeShape

/-!
# Small representatives and exact integer blocks over a principal ideal
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical BigOperators

open Metric PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)

variable {a : 𝓞 K} {p : Ideal (𝓞 K)}

/-- Choose a section of each principal residue map by rounding after
division. In the divided coordinates all representatives lie within
one unit of the origin. -/
structure ShortSection (e : Coordinates K) (a : 𝓞 K) (p : Ideal (𝓞 K)) where
  nonzero : a ≠ 0
  generated : Ideal.span {a} = p
  rep : (𝓞 K ⧸ p) → 𝓞 K
  residue : ∀ z, Ideal.Quotient.mk p (rep z) = z
  small : ∀ z, ∃ t : E, ‖t‖ ≤ 1 ∧ timeMul e a t = rawTime e (rep z)

theorem short_section (e : Coordinates K) (ha : a ≠ 0) (hp : Ideal.span {a} = p) :
    Nonempty (ShortSection e a p) := by
  have h (z : 𝓞 K ⧸ p) : ∃ r : 𝓞 K, Ideal.Quotient.mk p r = z ∧
      ∃ t : E, ‖t‖ ≤ 1 ∧ timeMul e a t = rawTime e r := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    let y := (timeMulEquiv e ha).symm (rawTime e x)
    let i := e.symm (fun j => ⌊y j⌋)
    have hi : Ideal.Quotient.mk p a = 0 := by
      rw [← hp,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    refine ⟨x-a*i,by rw [map_sub,map_mul,hi,zero_mul,sub_zero],y - rawTime e i,?_,?_⟩
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      change ‖y j - (e i j : ℝ)‖ ≤ 1
      rw [show e i = _ from e.apply_symm_apply _,Real.norm_eq_abs]
      exact (abs_of_nonneg (sub_nonneg.mpr (Int.floor_le (y j)))).trans_le
        (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one (y j)).le)
    · rw [map_sub,map_sub,timeMul_raw]
      exact congrArg (fun v => v - rawTime e (a*i))
        ((timeMulEquiv e ha).apply_symm_apply (rawTime e x))
  choose r hr hs using h
  exact ⟨⟨ha,hp,r,hr,hs⟩⟩

variable (s : ShortSection e a p)

theorem ShortSection.divide (x : 𝓞 K) :
    ∃ i, x = s.rep (Ideal.Quotient.mk p x) + a*i := by
  have hm : x - s.rep (Ideal.Quotient.mk p x) ∈ p :=
    Ideal.Quotient.eq.mp (s.residue _).symm
  obtain ⟨i,hi⟩ := Ideal.mem_span_singleton.mp (s.generated.ge hm)
  exact ⟨i,by rw [← hi,add_sub_cancel]⟩

theorem ShortSection.recover (z : 𝓞 K ⧸ p) (i : 𝓞 K) :
    Ideal.Quotient.mk p (s.rep z + a*i) = z := by
  have ha : Ideal.Quotient.mk p a = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem,← s.generated]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [map_add,map_mul,ha,zero_mul,add_zero,s.residue]

end SarnakK.OrdinaryLaw
