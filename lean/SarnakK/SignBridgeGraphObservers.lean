module

public import SarnakK.SignBridgeGraphNames
public import SarnakK.RaisingBridgeNilFamily

/-!
# Quantizing all observables for one chart by their values on a small grid
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev ColourMatrix

variable {e : Coordinates K} {p : Presentation} {M : Realization p} {s r D h : ℕ}

abbrev Observers (p : Presentation) :=
  {F : Space p.dim → ℂ // p.chart.Observable p.L F}

theorem observer_names (hm : NilSize M s D) (hd : 1 ≤ D) {a b : ℕ}
    (hx : UnitNames (Space p.dim) D 9 a) (hz : UnitNames ℂ D 9 b) :
    ∃ (U : Type) (_ : Fintype U), Fintype.card U ≤ D^(b*D^a) ∧
      ∃ q : Observers p → U, ∀ f g, q f = q g →
        ∀ x, ‖f.val x - g.val x‖ ≤ 4*((D:ℝ)^8)⁻¹ := by
  obtain ⟨t,ht,hu,q,hq⟩ := hx
  obtain ⟨z,hz,_,w,hw⟩ := hz
  let name (F : Observers p) (i : ↥t) := w (F.val i.val)
  refine ⟨↥t → ↥z,inferInstance,?_,name,?_⟩
  · rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,pow_mul]
    exact (Nat.pow_le_pow_left hz _).trans (Nat.pow_le_pow_right (one_le_pow₀ hd) ht)
  intro F G he x
  obtain ⟨y,hy,hxy⟩ := p.chart.reduce x
  rw [← hxy F.property,← hxy G.property]
  have hD : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  have hp := zero_lt_one.trans_le hD
  have h (U : Observers p) :
      ‖U.val y - (name U (q y)).val‖ ≤ 2*((D:ℝ)^8)⁻¹ := by
    have hl := (U.property.lip _ _).trans (hm.modulus _ _ hy (hu _ (q y).property))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U.val (q y).val) _).trans ?_
    rw [two_mul]
    refine add_le_add (hl.trans ((mul_le_mul_of_nonneg_left (hq _ hy) hp.le).trans_eq ?_))
      ((hw _ (U.property.unit _)).trans ?_)
    · field_simp
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ hD (by decide : 8 ≤ 9))
  have hg := h G
  rw [← he,norm_sub_rev] at hg
  exact (norm_sub_le_norm_sub_add_norm_sub _ (name F (q y)).val _).trans
    ((add_le_add (h F) hg).trans_eq (by ring))

end SarnakK.PrimeTransfer.MarkGraph
