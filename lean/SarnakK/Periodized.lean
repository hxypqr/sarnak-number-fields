module

public import SarnakK.NormOneHausdorff

/-!
# Periodization on the norm-one quotient

On a compact set S of representatives, only units in the compact set
S⁻¹ * tsupport F can contribute. One finite sum therefore works on
an entire neighbourhood of each representative. Multiplication by a
unit permutes the summands, giving a continuous function downstairs.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Topology Filter
open scoped Pointwise Classical

variable {K : Type} [Field K] [NumberField K]

theorem periodize_window (F : C(↥(normOne K), ℂ)) (hF : HasCompactSupport F)
    {S : Set ↥(normOne K)} (hS : IsCompact S) :
    ∃ E : Finset (𝓞 K)ˣ, ∀ x ∈ S, ∀ e ∉ E, F (x * normUnits K e) = 0 := by
  have hc : IsCompact (tsupport F) := hF
  have he := normUnits_finite (hS.inv.mul hc)
  refine ⟨he.toFinset, ?_⟩
  intro x hx e hne
  by_contra h
  have hm : x * normUnits K e ∈ tsupport F := subset_tsupport F h
  have hp := Set.mul_mem_mul (Set.inv_mem_inv.mpr hx) hm
  rw [inv_mul_cancel_left] at hp
  exact hne (he.mem_toFinset.mpr hp)

theorem continuous_unit_sum (F : C(↥(normOne K), ℂ)) (hF : HasCompactSupport F) :
    Continuous (fun x => ∑' e : (𝓞 K)ˣ, F (x * normUnits K e)) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨S,hS,hx⟩ := exists_compact_mem_nhds x
  obtain ⟨E,hE⟩ := periodize_window F hF hS
  have hc : Continuous (fun y => ∑ e ∈ E, F (y * normUnits K e)) :=
    continuous_finsetSum (f := fun e y => F (y * normUnits K e)) E
      (fun _ _ => F.continuous.comp (continuous_id.mul continuous_const))
  refine hc.continuousAt.congr ?_
  filter_upwards [hx] with y hy
  exact (tsum_eq_sum (hE y hy)).symm

theorem unit_sum_rel (F : C(↥(normOne K), ℂ)) (x y : ↥(normOne K))
    (h : QuotientGroup.leftRel (normUnits K).range x y) :
    (∑' e : (𝓞 K)ˣ, F (x * normUnits K e)) = ∑' e : (𝓞 K)ˣ, F (y * normUnits K e) := by
  obtain ⟨u,hu⟩ := QuotientGroup.leftRel_apply.mp h
  have hy : y = x * normUnits K u := by rw [hu, mul_inv_cancel_left]
  rw [hy]
  refine ((Equiv.mulLeft u).tsum_eq (fun e => F (x * normUnits K e))).symm.trans ?_
  refine tsum_congr fun e => ?_
  change F (x * normUnits K (u * e)) = F (x * normUnits K u * normUnits K e)
  rw [map_mul (normUnits K), mul_assoc]

def periodize (F : C(↥(normOne K), ℂ)) (hF : HasCompactSupport F) : C(AngQuot K, ℂ) where
  toFun q := Quotient.liftOn' q
    (fun x => ∑' e : (𝓞 K)ˣ, F (x * normUnits K e)) (unit_sum_rel F)
  continuous_toFun := by
    apply (QuotientGroup.isQuotientMap_mk (normUnits K).range).continuous_iff.mpr
    exact continuous_unit_sum F hF

theorem periodize_apply (F : C(↥(normOne K), ℂ)) (hF : HasCompactSupport F)
    (x : ↥(normOne K)) :
    periodize F hF (QuotientGroup.mk x) = ∑' e : (𝓞 K)ˣ, F (x * normUnits K e) := rfl

theorem periodize_hasSum (F : C(↥(normOne K), ℂ)) (hF : HasCompactSupport F)
    (x : ↥(normOne K)) :
    HasSum (fun e : (𝓞 K)ˣ => F (x * normUnits K e)) (periodize F hF (QuotientGroup.mk x)) := by
  obtain ⟨E,hE⟩ := periodize_window F hF (show IsCompact ({x} : Set ↥(normOne K)) from
    isCompact_singleton)
  have hz : ∀ e ∉ E, F (x * normUnits K e) = 0 := hE x (Set.mem_singleton x)
  rw [periodize_apply, tsum_eq_sum hz]
  exact hasSum_sum_of_ne_finset_zero hz

end SarnakK.Hecke
