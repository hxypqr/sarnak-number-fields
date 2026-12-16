module

public import SarnakK.RowSignProduct
public import SarnakK.TimedBalance

/-!
# Coordinate volume and enclosure of a moving archimedean ball
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw Frequency Metric
variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "M" => mixedEmbedding.mixedSpace K

/-- Coordinates send the archimedean embeddings of integral elements
to their integer vectors, with a real-linear inverse on the latter. -/
theorem ball_coordinates (e : Coordinates K) :
    ∃ F : M →L[ℝ] V, ∃ G : V →L[ℝ] M,
      (∀ n : 𝓞 K, F (arch K n) = rawTime e n) ∧
      (∀ n : 𝓞 K, G (rawTime e n) = arch K n) ∧ ∀ x : V, F (G x) = x := by
  obtain ⟨F,hF⟩ := arch_time_coordinates e
  let G : V →L[ℝ] M := LinearMap.toContinuousLinearMap
    ((Pi.basisFun ℝ J).constr ℝ (fun i => arch K (timeBasis e i)))
  have hG (i : J) : G (Pi.basisFun ℝ J i) = arch K (timeBasis e i) :=
    (Pi.basisFun ℝ J).constr_basis ℝ (fun j => arch K (timeBasis e j)) i
  have hb (i : J) : rawTime e (timeBasis e i) = Pi.basisFun ℝ J i := by
    funext j
    change (e (timeBasis e i) j:ℝ) = _
    rw [timeBasis,e.apply_symm_apply,Pi.basisFun_apply]
    by_cases h : j = i <;> simp [h]
  refine ⟨F,G,hF,?_,?_⟩
  · intro n
    have hn : (∑ i, (e n i) • timeBasis e i) = n := by
      apply e.injective
      funext j
      simp only [map_sum,map_zsmul,Finset.sum_apply,timeBasis,AddEquiv.apply_symm_apply,
        Pi.smul_apply,Pi.single_apply,smul_ite,smul_zero]
      simp
    rw [← hn]
    simp only [map_sum,map_zsmul,hb,hG]
  intro x
  have h := (Pi.basisFun ℝ J).sum_repr x
  rw [← h]
  simp only [map_sum,map_smul,hG,hF,hb]

def coordUnit (G : V →L[ℝ] M) : Set V := G ⁻¹' ball 0 1

def coordBall (G : V →L[ℝ] M) (c : V) (n r : ℝ) : Set V :=
  ((-(n • c)) + ·) ⁻¹' (((n*r)⁻¹ • ·) ⁻¹' coordUnit G)

theorem coordUnit_pos {F : M →L[ℝ] V} {G : V →L[ℝ] M} (h : ∀ x : V, F (G x) = x) :
    0 < volume.real (coordUnit G) := by
  have hU : coordUnit G ∈ 𝓝 (0 : V) :=
    (isOpen_ball.preimage G.continuous).mem_nhds (by simp)
  have hb : Bornology.IsBounded (coordUnit G) := by
    apply (isBounded_closedBall (x := (0:V)) (r := ‖F‖)).subset
    intro x hx
    rw [mem_closedBall,dist_zero_right,← h x]
    refine (F.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    simpa [coordUnit] using (show dist (G x) 0 < 1 from hx).le
  exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume hU).ne'
    hb.measure_lt_top.ne

theorem coordBall_volume (G : V →L[ℝ] M) (c : V) {n r : ℝ} (hn : 0 < n) (hr : 0 < r) :
    volume.real (coordBall G c n r) = (n*r)^dK * volume.real (coordUnit G) := by
  rw [measureReal_def,coordBall,measure_preimage_add,
    Measure.addHaar_preimage_smul volume (inv_ne_zero (mul_pos hn hr).ne'),
    Module.finrank_pi,Fintype.card_fin,inv_pow,inv_inv,abs_of_pos (by positivity),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),measureReal_def]

theorem mem_coordBall {G : V →L[ℝ] M} {c : V} (hc : G c = 1)
    {n r : ℝ} (hn : 0 < n) (hr : 0 < r) (x : V) :
    x ∈ coordBall G c n r ↔ n⁻¹ • G x ∈ ball (1 : M) r := by
  change G ((n*r)⁻¹ • (-(n • c) + x)) ∈ ball 0 1 ↔ _
  have he : (n*r)⁻¹ • (-(n • (1:M)) + G x) = r⁻¹ • (n⁻¹ • G x - 1) := by
    rw [mul_inv_rev,mul_smul,smul_add,smul_neg,inv_smul_smul₀ hn.ne',neg_add_eq_sub]
  rw [map_smul,map_add,map_neg,map_smul,hc,he,mem_ball,dist_zero_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_lt_iff₀ hr,mul_one,
    mem_ball,dist_eq_norm]

theorem coordBall_geometry {F : M →L[ℝ] V} {G : V →L[ℝ] M}
    (h : ∀ x : V, F (G x) = x) {c : V} (hc : G c = 1)
    {n r : ℝ} (hn : 0 < n) (hr : 0 < r) (hr' : r ≤ 1) :
    Convex ℝ (coordBall G c n r) ∧ MeasurableSet (coordBall G c n r) ∧
    ∀ x ∈ coordBall G c n r, ∀ i, |x i| ≤ (‖F‖ * (1 + ‖(1:M)‖)) * n := by
  have he : coordBall G c n r = (n⁻¹ • G) ⁻¹' ball (1:M) r :=
    Set.ext (mem_coordBall hc hn hr)
  rw [he]
  refine ⟨(convex_ball (1:M) r).linear_preimage ((n⁻¹ • G).toLinearMap),
    (isOpen_ball.preimage (n⁻¹ • G).continuous).measurableSet,?_⟩
  intro x hx i
  have hu : ‖n⁻¹ • G x‖ ≤ 1 + ‖(1:M)‖ := by
    have ht : ‖n⁻¹ • G x - 1‖ < r := by
      rw [← dist_eq_norm]
      exact hx
    linarith only [hr',ht,norm_sub_norm_le (n⁻¹ • G x) (1:M)]
  have hv := (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  rw [map_smul,h,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
    inv_mul_le_iff₀ hn,mul_comm n] at hv
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x i).trans hv

theorem ball_to_centred (e : Coordinates K) {n : ℕ} {x : 𝓞 K}
    (hx : ∀ i, |(e x i:ℝ)| ≤ n) : x ∈ centredBox e n := by
  rw [mem_centredBox,Nat.floor_natCast]
  intro i
  have hi : |e x i| ≤ (n:ℤ) := by exact_mod_cast hx i
  obtain ⟨h₁,h₂⟩ := abs_le.mp hi
  omega

/-- The enclosure and volume constant are fixed before choosing
either the physical scale or the relative radius. -/
theorem ballGeometry (e : Coordinates K) :
    ∃ b : ℝ, 0 < b ∧ ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ, 0 < n → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ Ω : Set V, Convex ℝ Ω ∧ MeasurableSet Ω ∧
        (∀ x ∈ Ω, ∀ i, |x i| ≤ ((L*n:ℕ):ℝ)) ∧ volume.real Ω = ((n:ℝ)*r)^dK * b ∧
        ∃ D : Finset (𝓞 K), (∀ x, x ∈ D ↔ (fun i => (e x i:ℝ)) ∈ Ω) ∧
          ∀ x, x ∈ D ↔ (n:ℝ)⁻¹ • arch K x ∈ ball (1:M) r := by
  obtain ⟨F,G,_,hG,h⟩ := ball_coordinates e
  obtain ⟨L,hL⟩ := exists_nat_gt (‖F‖ * (1 + ‖(1:M)‖))
  have hL' : 0 < L := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hL)
  refine ⟨_,coordUnit_pos h,L,hL',?_⟩
  intro n hn r hr hr'
  let c := rawTime e 1
  have hc : G c = 1 := (hG _).trans (map_one _)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let Ω := coordBall G c n r
  obtain ⟨hc',hm,hb⟩ := coordBall_geometry h hc hn' hr hr'
  have hbd (x) (hx : x ∈ Ω) (i) : |x i| ≤ ((L*n:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact (hb x hx i).trans (mul_le_mul_of_nonneg_right hL.le hn'.le)
  let D := (centredBox e ((L*n:ℕ):ℝ)).filter (fun x => rawTime e x ∈ Ω)
  have hd (x) : x ∈ D ↔ rawTime e x ∈ Ω := by
    unfold D
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hx => ball_to_centred e (hbd _ hx))
  refine ⟨Ω,hc',hm,hbd,coordBall_volume _ _ hn' hr,D,hd,fun x => ?_⟩
  rw [hd,mem_coordBall hc hn' hr,hG]

end SarnakK.PrimeClasses
