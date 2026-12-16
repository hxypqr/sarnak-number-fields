module

public import SarnakK.MixedKKaiCorollary
public import SarnakK.TimeMultiplication

/-!
# Restricting a full-box norm to a subbox

The normalizing factor is the number of admissible cubes in each box.
The sum of the extended function over the ambient cubes is exact.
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


open OrdinaryLaw

def restrictBox (B : Finset (𝓞 K)) (f : 𝓞 K → ℝ) (x : 𝓞 K) :=
  if x ∈ B then f x else 0

omit [NumberField K] in
theorem restrict_sum {B C : Finset (𝓞 K)} (h : B ⊆ C) (r : ℕ) (f : 𝓞 K → ℝ) :
    (∑ z ∈ cubesIn C r, ∏ v, restrictBox B f (cubeVertex C r z v)) =
      ∑ z ∈ cubesIn B r, ∏ v, f (cubeVertex B r z v) := by
  let D (A : Finset (𝓞 K)) := (cubesIn A r).image (parameters K A)
  let F (g : 𝓞 K → ℝ) (z : CubeSpace (𝓞 K) r) := ∏ v, g (vertex (𝓞 K) v z)
  have he (A : Finset (𝓞 K)) (g) :
      (∑ z ∈ cubesIn A r, ∏ v, g (cubeVertex A r z v)) = ∑ z ∈ D A, F g z := by
    unfold D
    rw [Finset.sum_image (parameters_inj K A).injOn]
    rfl
  rw [he,he]
  have hD : D B ⊆ D C := fun z hz => (parameter_image K C z).mpr
    (fun v => h ((parameter_image K B z).mp hz v))
  refine Eq.trans (Finset.sum_subset hD ?_).symm (Finset.sum_congr rfl ?_)
  · intro z _ hn
    have hz : ¬∀ v, vertex (𝓞 K) v z ∈ B := mt (parameter_image K B z).mpr hn
    obtain ⟨v,hv⟩ := not_forall.mp hz
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)
  intro z hz
  exact Finset.prod_congr rfl fun v _ => ite_eq_left ((parameter_image K B z).mp hz v)

omit [NumberField K] in
theorem restrict_uniformity {B C : Finset (𝓞 K)} (h : B ⊆ C) {r : ℕ} (hr : 1 ≤ r)
    {M : ℝ} (hM : 1 ≤ M) (hB : 0 < (cubesIn B r).card) (hC : 0 < (cubesIn C r).card)
    (hratio : ((cubesIn C r).card:ℝ) ≤ M * ((cubesIn B r).card:ℝ))
    (f : 𝓞 K → ℝ) :
    boxUniformity B r f ≤ M * boxUniformity C r (restrictBox B f) := by
  let U := boxUniformity C r (restrictBox B f)
  have hU : 0 ≤ U := boxUniformity_nonneg _ hr _
  have hu : 0 ≤ M := zero_le_one.trans hM
  have hb : 0 < ((cubesIn B r).card:ℝ) := by positivity
  have hc : 0 < ((cubesIn C r).card:ℝ) := by positivity
  apply le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^r ≠ 0) (by positivity : 0 ≤ M*U)
  have he : boxUniformity B r f ^ (2^r:ℕ) =
      U ^ (2^r:ℕ) * (((cubesIn C r).card:ℝ)/(cubesIn B r).card) := by
    unfold U
    rw [boxUniformity_pow B hr,boxUniformity_pow C hr,restrict_sum h]
    field_simp
  rw [he,mul_pow,mul_comm (M^_)]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mpr hratio |>.trans
    (le_self_pow₀ hM (by positivity))) (by positivity)

theorem ratio_eventually (e f : Coordinates K) (r c : ℕ) (hc : 0 < c) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ N : ℕ in atTop,
      let B := centredBox e N
      let C := centredBox f (↑(c*N):ℝ)
      0 < (cubesIn B r).card ∧ 0 < (cubesIn C r).card ∧
        ((cubesIn C r).card:ℝ) ≤ M * ((cubesIn B r).card:ℝ) := by
  let D := dK*(r+1)
  let V := volume.real (cubeBody dK r)
  have hv : 0 < V := cubeBody_volume_pos dK r
  have ht : Tendsto (fun N : ℕ => c*N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hc) tendsto_id
  have h₁ := (tendsto_order.mp (centred_count_nat e r)).1 (V/2) (by change V/2 < V; linarith)
  have h₂ := (tendsto_order.mp ((centred_count_nat f r).comp ht)).1 0 hv
  have h₃ := (tendsto_order.mp ((centred_count_nat f r).comp ht)).2 (V*2)
    (by change V < V*2; linarith)
  refine ⟨4*(c:ℝ)^D,one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by exact_mod_cast hc)),?_⟩
  filter_upwards [h₁,h₂,h₃,eventually_gt_atTop 0] with N hB hC hC' hN
  have ha := (lt_div_iff₀ (by positivity)).mp hB
  have hb := (lt_div_iff₀ (by positivity)).mp hC
  have hd := (div_lt_iff₀ (by positivity)).mp hC'
  intro B C
  rw [zero_mul] at hb
  refine ⟨Nat.cast_pos.mp ((show 0 < V/2 * (N:ℝ)^D by positivity).trans ha),Nat.cast_pos.mp hb,?_⟩
  conv_rhs at hd => rw [Nat.cast_mul,mul_pow]
  refine hd.le.trans ?_
  exact le_trans (le_of_eq (by unfold D; ring)) (mul_le_mul_of_nonneg_left ha.le
    (show 0 ≤ 4*(c:ℝ)^D by positivity))

end SarnakK.PrimeClasses.Kai
