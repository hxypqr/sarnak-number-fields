module

public import SarnakK.RowSignSandwich

/-!
# A uniform unweighted error in the two-form normalization
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

private theorem square_dyadic (C : ℝ) :
    ∀ᶠ i : ℕ in atTop, C*(i:ℝ)^2 < 2^i := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (show (1:ℝ) < 2 by norm_num)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with i hi
  change C * ((i:ℝ)^2 / 2^i) < 1 at hi
  rwa [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hi

theorem dyadic_floor_le {i : ℕ} {R : ℝ} (hR : 2^i ≤ R) :
    (2:ℝ)^i ≤ (⌊R⌋₊:ℝ) := by
  have h : (2:ℕ)^i ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR)
  exact_mod_cast h

private theorem power_change {X Y A r α : ℝ} {k : ℕ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hr : 0 < r) (hk : 0 < k)
    (h : |X - Y| ≤ A) (hmax : max X Y ≤ 3*r)
    (hα : 0 ≤ α) (hδ : A*k ≤ α*r) : |X^k - Y^k| ≤ α * (3*r)^k := by
  have H := abs_pow_sub_pow_le X Y k
  rw [abs_of_nonneg hX,abs_of_nonneg hY] at H
  refine H.trans ?_
  calc
    _ ≤ α * (3*r) * (3*r)^(k-1) :=
      mul_le_mul
        (((mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (k:ℝ))).trans hδ).trans
          (mul_le_mul_of_nonneg_left (by linarith) hα))
        (pow_le_pow_left₀ (le_max_of_le_left hX) hmax _) (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc,← pow_succ',Nat.sub_add_cancel hk]

theorem kai_empty_rate (e : Coordinates K) (m : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ R : ℝ, 2^i ≤ R → ∀ w : ℕ, classModulus w ≤ i →
      ∀ b : CubeSpace (𝓞 K) m,
      |((latticeDomain K (centredBox e R) w b).card:ℝ) - volume.real (classBody e w b R)| ≤
        (i:ℝ)⁻¹ * (classScale R : ℝ)^(dK*(m+1)) := by
  let k := dK*(m+1)
  let V := volume.real (cubeBody dK m)
  have hk : 0 < k := Nat.mul_pos Module.finrank_pos (Nat.succ_pos m)
  have hV : 0 < V := cubeBody_volume_pos dK m
  filter_upwards [square_dyadic ((m:ℝ)+1),square_dyadic (V*((m:ℝ)+1)*k),
    eventually_ge_atTop (1:ℕ)] with i h₁ h₂ hi
  intro R hR w hw b
  let r := (⌊R⌋₊:ℝ)
  let q := (classModulus w:ℝ)
  let a := q*((m:ℝ)+1)
  let B := realParameters e b
  have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hi₀ : 0 < (i:ℝ) := zero_lt_one.trans_le hi'
  have hr : (2:ℝ)^i ≤ r := dyadic_floor_le hR
  have hq : 1 ≤ q := by unfold q; exact_mod_cast (show 1 ≤ classModulus w from classModulus_pos w)
  have hq' : q ≤ i := by unfold q; exact_mod_cast hw
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have ha : 0 < a := by unfold a; positivity
  have har : a < r := by
    refine lt_of_le_of_lt ?_ (h₁.trans_le hr)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hq'.trans (by nlinarith)) (by positivity)
  have hr' := ha.trans har
  have hD := affine_sandwich (flatten e m) (latticeDomain K (centredBox e R) w b)
    B hq₀ har (fun z => mem_classBody e w b z R (Nat.cast_pos.mp hr'))
  have hcost : a*k ≤ ((i:ℝ)⁻¹/V)*r := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hV,le_inv_mul_iff₀ hi₀]
    calc
      _ = V*((m:ℝ)+1)*k * (i*q) := by unfold a; ring
      _ ≤ V*((m:ℝ)+1)*k * (i:ℝ)^2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq' hi₀.le) (by positivity)
      _ ≤ r := h₂.le.trans hr
  have hvol (u : ℝ) (hu : 0 < u) (h : |u - r| ≤ a) :
      |volume.real (affineBody B q u) - volume.real (affineBody B q r)| ≤
      (i:ℝ)⁻¹ * (classScale R : ℝ)^k := by
    have hb := power_change hu.le hr'.le hr' hk h
      (by have := (abs_le.mp h).2; exact max_le (by linarith) (by linarith))
      (by positivity : 0 ≤ (i:ℝ)⁻¹/V) hcost
    rw [affineBody_volume B hq₀ hu,affineBody_volume B hq₀ hr',← mul_sub,abs_mul]
    change |V/q^k| * |u^k-r^k| ≤ _
    rw [abs_of_pos (by positivity : 0 < V/q^k)]
    refine (mul_le_mul (div_le_self hV.le (one_le_pow₀ hq)) hb (abs_nonneg _) hV.le).trans_eq ?_
    have he : (classScale R : ℝ) = 3*r := by simp [classScale,r]
    rw [he]
    field_simp
  have hup := (abs_le.mp (hvol (r+a) (by positivity) (by simp [abs_of_pos ha]))).2
  have hlo := (abs_le.mp (hvol (r-a) (sub_pos.mpr har) (by
    rw [sub_sub_cancel_left,abs_neg,abs_of_pos ha]))).1
  exact abs_le.mpr ⟨hlo.trans (sub_le_sub_right hD.1 _), (sub_le_sub_right hD.2 _).trans hup⟩

end SarnakK.PrimeClasses
