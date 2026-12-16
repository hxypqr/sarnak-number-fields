module

public import SarnakK.KaiKResidueGeoDefs
public import SarnakK.RaisingBridgeProfiles
public import SarnakK.AngularLift

/-! # Choosing a balanced unit for each good cell centre -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw Hecke MeasureTheory ColourMatrix Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
local notation "V" => mixedEmbedding.mixedSpace K
local notation "J" => Fin (Module.finrank ℚ K)

open mixedEmbedding
variable {C L D N Q : ℝ} {z : 𝓞 K} {u : (𝓞 K)ˣ}

theorem balance_centres (K : Type) [Field K] [NumberField K] :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ z : 𝓞 K, mixedEmbedding.norm (arch K z) ≠ 0 →
      ∃ u : (𝓞 K)ˣ, (Hecke.radius (arch K z))⁻¹ • arch K (z*u.val) ∈ mixedBand K L := by
  obtain ⟨A,hA,hrep⟩ := angular_representatives K
  obtain ⟨C,_,hc⟩ := ((hA.union (hA.image continuous_inv)).image
    (normOne_closedEmbedding K).continuous).isBounded.exists_pos_norm_le
  let L := max 1 C
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨L,le_max_left _ _,fun z hz => ?_⟩
  obtain ⟨a,ha,he⟩ := hrep (QuotientGroup.mk' (normUnits K).range (direction (arch K z)))
  have hm : (direction (arch K z))⁻¹ * a ∈ (normUnits K).range := QuotientGroup.eq.mp he.symm
  obtain ⟨u,hu⟩ := hm
  have hh : a = direction (arch K z) * normUnits K u := by rw [hu,mul_inv_cancel_left]
  have ha' : a.val.val = (Hecke.radius (arch K z))⁻¹ • arch K (z*u.val) := by
    rw [hh,map_mul]
    change (direction (arch K z)).val.val * (normUnits K u).val.val = _
    rw [direction_val hz,normUnits_val,smul_mul_assoc]
  refine ⟨u,?_⟩
  rw [← ha']
  intro v
  have hi : normAtPlace v (a⁻¹).val.val ≤ L :=
    (place_norm_le _ _).trans ((hc _ ⟨a⁻¹,Or.inr ⟨a,ha,rfl⟩,rfl⟩).trans (le_max_right _ _))
  refine ⟨?_,(place_norm_le _ _).trans ((hc _ ⟨a,Or.inl ha,rfl⟩).trans (le_max_right _ _))⟩
  rw [inv_le_iff_one_le_mul₀ hL]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (normAtPlace_nonneg _ _))
  rw [← map_mul,show a.val.val * (a⁻¹).val.val = 1 from a.val.val_inv,map_one]

theorem bounds_radius {x : V} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hl : ∀ v, a ≤ normAtPlace v x) (hu : ‖x‖ ≤ b) :
    mixedEmbedding.norm x ≠ 0 ∧ a ≤ Hecke.radius x ∧ Hecke.radius x ≤ b := by
  have h : a^dK ≤ mixedEmbedding.norm x ∧ mixedEmbedding.norm x ≤ b^dK := by
    rw [mixedEmbedding.norm_apply,← InfinitePlace.sum_mult_eq (K:=K),
      ← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow_eq_pow_sum]
    exact ⟨Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ =>
        pow_le_pow_left₀ ha.le (hl v) _,
      Finset.prod_le_prod₀ (fun v _ => pow_nonneg (normAtPlace_nonneg v x) _) fun v _ =>
        pow_le_pow_left₀ (normAtPlace_nonneg _ _) ((place_norm_le _ _).trans hu) _⟩
  have hn := ((pow_pos ha _).trans_le h.1).ne'
  have hd : dK ≠ 0 := Module.finrank_pos.ne'
  refine ⟨hn,(pow_le_pow_iff_left₀ ha.le (Hecke.radius_pos hn).le hd).mp ?_,
    (pow_le_pow_iff_left₀ (Hecke.radius_pos hn).le hb hd).mp ?_⟩
  · rw [Hecke.radius_pow]; exact h.1
  · rw [Hecke.radius_pow]; exact h.2

theorem unit_sizes (hn : 0 < N) (hd : 0 < D) (hL : 0 < L) (hq : 0 < Q)
    (hl : ∀ v, N/(2*D) ≤ normAtPlace v (arch K z)) (hu : ‖arch K z‖ ≤ C*N)
    (hb : Q⁻¹ • arch K (z*u.val) ∈ mixedBand K L) :
    ‖arch K u.val‖ ≤ L*Q*(2*D)/N ∧ ‖arch K (↑u⁻¹)‖ ≤ C*N*L/Q := by
  rw [norm_eq_sup'_normAtPlace,norm_eq_sup'_normAtPlace]
  constructor
  · refine Finset.sup'_le _ _ fun v _ => ?_
    have hv := (hb v).2
    rw [normAtPlace_smul,abs_of_pos (inv_pos.mpr hq),inv_mul_le_iff₀ hq,
      map_mul,map_mul] at hv
    have hx := (mul_le_mul_of_nonneg_right (hl v) (normAtPlace_nonneg v (arch K u.val))).trans hv
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hx
    rw [le_div_iff₀ hn]
    rw [mul_comm _ N]
    exact hx.trans_eq (by ring)
  refine Finset.sup'_le _ _ fun v _ => ?_
  have hv := (hb v).1
  rw [normAtPlace_smul,abs_of_pos (inv_pos.mpr hq),le_inv_mul_iff₀ hq] at hv
  have hx := mul_le_mul_of_nonneg_right hv (normAtPlace_nonneg v (arch K (↑u⁻¹)))
  rw [← map_mul,← map_mul,mul_assoc z,Units.mul_inv,mul_one] at hx
  have hh := hx.trans ((place_norm_le _ _).trans hu)
  rw [le_div_iff₀ hq]
  have hm := mul_le_mul_of_nonneg_right hh hL.le
  exact le_trans (le_of_eq (by field_simp)) hm

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
