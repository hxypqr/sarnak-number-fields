module

public import SarnakK.RowBridgeBalancing

/-!
# Absolute norm separation in rotated integral windows
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical BigOperators

open Metric PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)
variable {G : RowGeometry e} {A B : EntropyWindow e R U}
    (s : BalancedWindow G A) (t : BalancedWindow G B)

def BalancedWindow.scale (s : BalancedWindow G A) : ℝ :=
  Ideal.absNorm (Ideal.span {s.a})

theorem BalancedWindow.scale_pos : 0 < s.scale := zero_lt_one.trans_le s.unit_lower

theorem BalancedWindow.count : (Fintype.card A.V : ℝ) = s.scale * (2*(s.L:ℝ)+1)^dK := by
  rw [s.shape.card]
  unfold BalancedWindow.scale
  push_cast
  rfl

include s in
set_option maxHeartbeats 1200000 in
theorem BalancedWindow.difference (x y : A.V) :
    (Ideal.absNorm (Ideal.span {A.site x - A.site y}) : ℝ) ≤
      G.C * Fintype.card A.V := by
  obtain ⟨ρ,hρ,he,hop,_⟩ := s.balanced
  obtain ⟨u,hu,hx⟩ := s.shape.outer x
  obtain ⟨v,hv,hy⟩ := s.shape.outer y
  have hb := G.one
  have h : ‖rawTime e (A.site x - A.site y)‖ ≤
      2*G.B*ρ*(2*(s.L:ℝ)+1) := by
    rw [map_sub,← hx,← hy,← map_sub]
    refine ((timeMul e s.a).le_opNorm _).trans ?_
    calc
      _ ≤ G.B * ρ * (2 * (2*(s.L:ℝ)+1)) := by
        refine mul_le_mul hop ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by positivity)
        linarith [Nat.cast_nonneg (α := ℝ) s.L]
      _ = _ := by ring
  have hd := G.diameter _ (by positivity : 0 ≤ 2*G.B*ρ*(2*(s.L:ℝ)+1)) (A.site x-A.site y)
    (fun j => by
      change |rawTime e (A.site x - A.site y) j| ≤ _
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ j).trans h)
  refine hd.trans ?_
  rw [mul_pow,mul_pow (2*G.B),he,s.count]
  unfold BalancedWindow.scale
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right G.cost (by positivity)) (by positivity)

theorem BalancedWindow.growth {z : ℝ} (he : t.scale = s.scale*z)
    (hl : t.L ≤ s.L) : (Fintype.card B.V : ℝ) ≤ z * Fintype.card A.V := by
  rw [t.count,s.count,he,mul_comm s.scale z,mul_assoc]
  have hp : 0 < z := pos_of_mul_pos_right (t.scale_pos.trans_eq he) s.scale_pos.le
  have := s.scale_pos
  gcongr

theorem BalancedWindow.separated {z : ℝ} (he : t.scale = s.scale*z)
    (hl : t.L ≤ s.L) {d i : ℕ} (hd : z ≤ d)
    (hi : G.C * Fintype.card A.V < (i:ℝ)) (x y : B.V) :
    Ideal.absNorm (Ideal.span {B.site x - B.site y}) < d*i := by
  have hp : 0 < z := pos_of_mul_pos_right (t.scale_pos.trans_eq he) s.scale_pos.le
  have hc : 0 ≤ G.C := (by norm_num : (0:ℝ) ≤ 2).trans G.large
  have h : (Ideal.absNorm (Ideal.span {B.site x - B.site y}) : ℝ) < (d:ℝ)*i := by
    refine (t.difference x y).trans_lt ?_
    calc
      _ ≤ G.C * (z * Fintype.card A.V) :=
        mul_le_mul_of_nonneg_left (s.growth t he hl) hc
      _ = z * (G.C * Fintype.card A.V) := by ring
      _ < z*i := mul_lt_mul_of_pos_left hi hp
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)
  exact_mod_cast h

end SarnakK.OrdinaryLaw
