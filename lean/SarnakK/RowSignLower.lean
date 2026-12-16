module

public import SarnakK.RowSignRound

/-!
# The reporting degree is supported already on the initial network
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open Overlap RobustSet
variable {K : Type} [Field K] [NumberField K]
    {I P S : Finset (𝓞 K)} {G : Arcs I P} {t u C σ : ℝ}

omit [NumberField K] in
theorem Network.lower (h : Network G S t) (hu : 0 < u) (hle : u ≤ t) : Network G S u := by
  refine ⟨h.prime,h.injective,h.unique,h.symmetric,h.distinct,h.subset,h.nonempty,hu,?_⟩
  intro x hx
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
    (by norm_num : (0:ℝ) ≤ 2)).trans (h.degree x hx)

omit [NumberField K] in
theorem Network.degree_le_two (h : Network G S t) (hp : 0 < (P.card:ℝ)) : t ≤ 2 := by
  obtain ⟨x,hx⟩ := h.nonempty
  have hd := (h.degree x hx).trans (h.max_degree x hx)
  exact le_of_mul_le_mul_right (by linarith only [hd] : t*(P.card:ℝ)^2 ≤ 2*(P.card:ℝ)^2)
    (by positivity)

theorem layer_degree_le (ht : 0 < t) (ht' : t ≤ 2) (hc : 1 ≤ C) (σ : ℝ) :
    layerDegree C (t/2) σ ≤ t := by
  have hd : 0 ≤ t/2 := by positivity
  have hd' : t/2 ≤ 1 := by linarith
  have hn : 1/(2*C) * (t/2)^3/2 ≤ 1 := by
    refine (div_le_one (by norm_num : (0:ℝ) < 2)).mpr ?_
    exact ((mul_le_of_le_one_left (by positivity) ((div_le_one
      (by positivity : 0 < 2*C)).mpr (by linarith))).trans
      (pow_le_one₀ hd hd')).trans one_le_two
  have hm : coreMass C (t/2) ≤ 1 := by
    unfold coreMass
    exact (div_le_one (by positivity)).mpr ((pow_le_one₀ (by positivity) hn).trans
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by norm_num)))
  exact (min_le_left _ _).trans (show firstDegree C (t/2) ≤ t by
    unfold firstDegree
    linarith only [mul_le_of_le_one_right hd hm,ht])

omit [NumberField K] in
theorem Network.layer (h : Network G S t) (hp : 0 < (P.card:ℝ)) (hc : 1 ≤ C)
    (hσ : 0 < σ) : Network G S (layerDegree C (t/2) σ) :=
  h.lower (degree_thresholds (zero_lt_one.trans_le hc) (half_pos h.pos) hσ).2.2.1
    (layer_degree_le h.pos (h.degree_le_two hp) hc σ)

end SarnakK.SimLift
