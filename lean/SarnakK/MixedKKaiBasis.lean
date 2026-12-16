module

public import SarnakK.MixedKKaiCorollary
public import SarnakK.TimeMultiplication

/-!
# Convex domains for an arbitrary choice of integral basis
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


open OrdinaryLaw Metric
local notation "J" => Fin dK
local notation "V" => (Fin dK → ℝ)

def betweenBases (e f : Coordinates K) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    ((Pi.basisFun ℝ J).constr ℝ (fun i => rawTime f (timeBasis e i)))

theorem betweenBases_raw (e f : Coordinates K) (x : 𝓞 K) :
    betweenBases e f (rawTime e x) = rawTime f x := by
  have he (i : J) : rawTime e (timeBasis e i) = Pi.basisFun ℝ J i := by
    funext j
    change (e (timeBasis e i) j : ℝ) = _
    rw [timeBasis,e.apply_symm_apply,Pi.basisFun_apply]
    by_cases h : j = i <;> simp [h]
  have hb (i : J) : betweenBases e f (rawTime e (timeBasis e i)) =
      rawTime f (timeBasis e i) := by
    rw [he]
    exact (Pi.basisFun ℝ J).constr_basis ℝ (fun j => rawTime f (timeBasis e j)) i
  have hx : (∑ i, (e x i) • timeBasis e i) = x := by
    apply e.injective
    funext j
    simp only [map_sum,map_zsmul,Finset.sum_apply,timeBasis,AddEquiv.apply_symm_apply,
      Pi.smul_apply,Pi.single_apply,smul_ite,smul_zero]
    simp
  rw [← hx]
  simp only [map_sum,map_zsmul,hb]

theorem mem_centred_raw (e : Coordinates K) (N : ℕ) (x : 𝓞 K) :
    x ∈ centredBox e N ↔ rawTime e x ∈ closedBall (0 : V) N := by
  rw [mem_centredBox,Nat.floor_natCast,mem_closedBall,dist_zero_right,
    pi_norm_le_iff_of_nonneg (by positivity)]
  refine forall_congr' fun i => ?_
  change _ ↔ ‖(e x i:ℝ)‖ ≤ (N:ℝ)
  rw [Real.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs]
  norm_cast

theorem convex_enclosure (e f : Coordinates K) :
    ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ,
      centredBox e N ⊆ centredBox f (↑(c*N):ℝ) ∧
      ∃ Ω : Set V, Convex ℝ Ω ∧ Ω ⊆ closedBall 0 (↑(c*N):ℝ) ∧
        ∀ x, x ∈ centredBox e N ↔ rawTime f x ∈ Ω := by
  obtain ⟨c,hc⟩ := exists_nat_gt ‖betweenBases e f‖
  have hc' : 0 < c := Nat.cast_pos.mp ((norm_nonneg _).trans_lt hc)
  refine ⟨c,hc',fun N => ?_⟩
  have hs : centredBox e N ⊆ centredBox f (↑(c*N):ℝ) := by
    intro x hx
    rw [mem_centred_raw,mem_closedBall,dist_zero_right,← betweenBases_raw e f,Nat.cast_mul]
    rw [mem_centred_raw,mem_closedBall,dist_zero_right] at hx
    exact ((betweenBases e f).le_opNorm _).trans
      (mul_le_mul hc.le hx (norm_nonneg _) (by positivity))
  refine ⟨hs,closedBall 0 (↑(c*N):ℝ) ∩
      (betweenBases f e) ⁻¹' (closedBall 0 (N:ℝ)),?_,Set.inter_subset_left,?_⟩
  · exact (convex_closedBall _ _).inter
      ((convex_closedBall _ _).linear_preimage (betweenBases f e).toLinearMap)
  intro x
  rw [Set.mem_inter_iff,Set.mem_preimage,betweenBases_raw,← mem_centred_raw,← mem_centred_raw]
  exact ⟨fun hx => ⟨hs hx,hx⟩,And.right⟩

end SarnakK.PrimeClasses.Kai
