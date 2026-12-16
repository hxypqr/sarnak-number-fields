module

public import SarnakK.KaiKBoxGrid
public import SarnakK.RowEnclosure
public import SarnakK.KaiKBoxUndilate

/-!
# From a discrete translated subcube to the ambient comparison ball
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw PrimeTransfer Filter MvPolynomial Horizontal

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "G" => 𝓞 K

local notation "J" => Fin dK
local notation "V" => (Fin dK → ℝ)

private theorem lattice_grid (e : Coordinates K) {s l : ℕ} (hl : s+1 ≤ l)
    (v : J → Fin (s+1)) : ∃ t ∈ cube e l,
      rawTime e t = ((l/(s+1):ℕ):ℝ) • (fun j => ((v j).val:ℝ)) := by
  let a := l/(s+1)
  have ha : 0 < a := Nat.div_pos hl (by omega)
  let t := e.symm fun j => ((a*(v j).val:ℕ):ℤ)
  refine ⟨t,?_,?_⟩
  · rw [mem_cube_coords]
    intro j
    simp only [t,e.apply_symm_apply]
    refine ⟨by positivity,?_⟩
    have hh := (Nat.mul_lt_mul_of_pos_left (v j).isLt ha).trans_le (Nat.div_mul_le_self l (s+1))
    exact_mod_cast hh
  · funext j
    change ((e t j:ℤ):ℝ) = (a:ℝ)*(v j).val
    simp only [t,e.apply_symm_apply]
    norm_cast

private theorem grid_scale {s l : ℕ} (hl : s+1 ≤ l) :
    (l:ℝ) ≤ (2*((s:ℝ)+1))*((l/(s+1):ℕ):ℝ) := by
  have ha : 0 < l/(s+1) := Nat.div_pos hl (by omega)
  have hr := Nat.mod_lt l (by omega : 0 < s+1)
  have hu := Nat.mod_add_div l (s+1)
  have hn := Nat.le_mul_of_pos_right (s+1) ha
  have hb : l ≤ 2*(s+1)*(l/(s+1)) := by
    rw [mul_assoc]
    omega
  exact_mod_cast hb

/-- A polynomial bounded on the lattice points of a dilated cube
extrapolates on the ambient coordinates. Only a ratio of lengths enters
the bound. The starting point and the step can vary with the edge. -/
theorem cube_enlarge (e : Coordinates K) (s : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {P : MvPolynomial J ℝ} {m : G} {l d : ℕ} {B T : ℝ},
      P.totalDegree ≤ s → s+1 ≤ l → 0 < d → 0 ≤ B → 1 ≤ T →
      (∀ t ∈ cube e l, |eval (rawTime e (m+d*t)) P| ≤ B) →
      ∀ x : V, ‖x-rawTime e m‖ ≤ T*l → |eval x P| ≤ A*B*T^s := by
  obtain ⟨A,hA,h⟩ := grid_growth J s
  let c := 2*((s:ℝ)+1)
  have hc : 1 ≤ c := by unfold c; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hc₀ := zero_lt_one.trans_le hc
  refine ⟨A*c^s,by positivity,?_⟩
  intro P m l d B T hP hl hd hB hT hb x hx
  let a := l/(s+1)
  have ha : 0 < a := Nat.div_pos hl (by omega)
  let H := (d:ℝ)*a
  have hH : 0 < H := by unfold H; positivity
  let z := rawTime e m
  let R := rescale z H P
  have hnodes (v : J → Fin (s+1)) : |eval (fun j => ((v j).val:ℝ)) R| ≤ B := by
    obtain ⟨t,ht,he⟩ := lattice_grid e hl v
    have hv := hb t ht
    rw [map_add, ← nsmul_eq_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, he, smul_smul] at hv
    rw [show R = rescale z H P from rfl, rescale_eval]
    exact hv
  have hT₀ := zero_lt_one.trans_le hT
  have hdist : x ∈ Metric.closedBall z (T*c*H) := by
    rw [Metric.mem_closedBall,dist_eq_norm,mul_assoc]
    refine hx.trans (mul_le_mul_of_nonneg_left ((grid_scale hl).trans ?_) hT₀.le)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (Nat.one_le_cast.mpr hd)) hc₀.le
  have hu := h R ((rescale_degree _ _ _).trans hP) B (T*c) hB
    (one_le_mul_of_one_le_of_one_le hT hc) hnodes _ (rescale_norm hH hdist)
  unfold R at hu
  rw [rescale_inverse _ _ hH, mul_pow] at hu
  exact hu.trans_eq (by ring)

end SarnakK.PrimeTransfer.MarkGraph
