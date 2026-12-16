module

public import SarnakK.MixedKKaiGateBound
public import SarnakK.MixedKKaiShell

/-!
# A quantitative passage from full-box cancellation to every smaller basis box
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


def coarseCost (d m c : ℕ) : ℝ :=
  stripCost d * (3*(c:ℝ))^(d*m) + 7^(d*2)*(6*(c:ℝ))^(d*(m+1))

theorem coarseCost_nonneg (d m c : ℕ) : 0 ≤ coarseCost d m c := by
  have := stripCost_nonneg d
  unfold coarseCost
  positivity

theorem shell_cost (e b : Coordinates K) (m : ℕ) {c N : ℕ} (hc : 0 < c)
    {D M : ℝ} (hM : 0 ≤ M) (hD : 1 ≤ D) (hN : D ≤ (N:ℝ)) :
    ((shell e N (mesh N D)).card:ℝ) * ((centredBox b (↑(c*N):ℝ)).card:ℝ)^m * M^(2^m:ℕ) ≤
      stripCost dK * (3*(c:ℝ))^(dK*m) * ((N:ℝ)^(dK*(m+1)) * M^(2^m:ℕ) / D) := by
  have hn : 0 < N := Nat.cast_pos.mp (zero_lt_one.trans_le (hD.trans hN))
  have he : ((centredBox b (↑(c*N):ℝ)).card:ℝ) ≤ (3*((c:ℝ)*N))^dK := by
    rw [head_count,← Nat.cast_mul]
    exact pow_le_pow_left₀ (by positivity) (by
      have h : (1:ℝ) ≤ ↑(c*N) := by exact_mod_cast Nat.mul_pos hc hn
      linarith) _
  have h₁ := shell_count_bound e hD hN
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h₁
    (pow_le_pow_left₀ (by positivity) he m) (by positivity)
    ((Nat.cast_nonneg _).trans h₁)) (by positivity : 0 ≤ M^(2^m:ℕ))).trans ?_
  rw [← pow_mul,Nat.mul_add dK m 1,mul_one,pow_add,← mul_assoc 3,mul_pow]
  exact le_of_eq (by ring)

theorem label_cost (e : Coordinates K) (m c : ℕ) {N : ℕ}
    {D M U : ℝ} (hM : 1 ≤ M) (hD : 1 ≤ D) (hN : D ≤ (N:ℝ))
    (hU : 0 ≤ U) (hu : U ≤ (D^(dK*2+1))⁻¹) :
    ((labels e N (mesh N D)).card:ℝ)^2 *
      (U * (2*(classScale (↑(c*N):ℝ):ℝ))^(dK*(m+1)) * M^(2^m-1)) ≤
      7^(dK*2)*(6*(c:ℝ))^(dK*(m+1)) * ((N:ℝ)^(dK*(m+1)) * M^(2^m:ℕ) / D) := by
  have hd := zero_lt_one.trans_le hD
  have hm := zero_lt_one.trans_le hM
  have he : 2*(classScale (↑(c*N):ℝ):ℝ) = (6*(c:ℝ))*N := by
    rw [classScale,Nat.floor_natCast]
    push_cast
    ring
  rw [he]
  refine le_trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (label_count e hD hN) 2)
    (mul_le_mul (mul_le_mul_of_nonneg_right hu (by positivity))
      (pow_le_pow_right₀ hM (Nat.sub_le (2^m) 1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) ?_
  rw [← pow_mul,mul_pow,pow_succ D,mul_pow]
  field_simp
  exact le_of_eq (by ring)

theorem coarse_bound (hm : 2 ≤ m) (e b : Coordinates K) {N c : ℕ} (hc : 0 < c)
    (hB : centredBox e N ⊆ centredBox b (↑(c*N):ℝ)) (f : 𝓞 K → ℝ) {M D : ℝ}
    (hM : 1 ≤ M) (hf : ∀ x ∈ centredBox b (↑(c*N):ℝ), |f x| ≤ M)
    (hD : 1 ≤ D) (hN : D ≤ (N:ℝ))
    (hu : boxUniformity (centredBox b (↑(c*N):ℝ)) (2^m-1) f ≤ (D^(dK*2+1))⁻¹) :
    boxRaw (centredBox e N) m f ≤
      coarseCost dK m c * ((N:ℝ)^(dK*(m+1)) * M^(2^m:ℕ) / D) := by
  have hn : 0 < N := Nat.cast_pos.mp (zero_lt_one.trans_le (hD.trans hN))
  have hr : 1 ≤ ⌊(↑(c*N):ℝ)⌋₊ := by rw [Nat.floor_natCast]; exact Nat.mul_pos hc hn
  have hm' : 0 < 2^m-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))
  have hm₀ := zero_lt_one.trans_le hM
  rw [coarseCost,add_mul]
  exact (gate_bound e N (mesh N D) hm b hr (mesh_bounds hD hN).1 hB f hm₀ hf).trans
    (add_le_add (shell_cost e b m hc hm₀.le hD hN)
      (label_cost e m c hM hD hN (boxUniformity_nonneg _ hm' _) hu))

end SarnakK.PrimeClasses.Kai
