module

public import SarnakK.KaiKBallSum

/-!
# Coordinate control of moving archimedean balls
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators
open OrdinaryLaw Frequency Metric

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "M" => mixedEmbedding.mixedSpace K

namespace BallSieve

structure Frame (e : Coordinates K) where
  F : M →L[ℝ] V
  G : V →L[ℝ] M
  inv : ∀ t, F (G t) = t
  int : ∀ x, G (rawTime e x) = arch K x
  L : ℕ
  scale : ‖F‖ * (3 + ‖(1:M)‖) < L

theorem frame_exists (e : Coordinates K) : Nonempty (Frame e) := by
  obtain ⟨F,G,_,hG,h⟩ := ball_coordinates e
  obtain ⟨L,hL⟩ := exists_nat_gt (‖F‖ * (3 + ‖(1:M)‖))
  exact ⟨F,G,h,hG,L,hL⟩

namespace Frame
variable {e : Coordinates K} (B : Frame e) {n H : ℕ} {r : ℝ}

theorem pos : 0 < B.L := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) B.scale)

def c := ‖B.G‖ + 1

theorem c_pos : 0 < B.c := by unfold c; positivity

def unitVol := volume.real (coordUnit B.G)

theorem vol_pos : 0 < B.unitVol := coordUnit_pos B.inv

def radius (n : ℕ) (t : V) := dist ((n:ℝ)⁻¹ • B.G t) (1:M)

def width (n H : ℕ) := B.c * H / n

def points (n : ℕ) (r : ℝ) :=
  (centredBox e ((B.L*n:ℕ):ℝ)).filter fun x => B.radius n (rawTime e x) < r

theorem contained (n : ℕ) (r : ℝ) :
    B.points n r ⊆ centredBox e ((B.L*n:ℕ):ℝ) :=
  Finset.filter_subset _ _

theorem enclose (hn : 0 < n) {x : 𝓞 K} (hx : B.radius n (rawTime e x) < 3) :
    x ∈ centredBox e ((B.L*n:ℕ):ℝ) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ht : ‖(n:ℝ)⁻¹ • B.G (rawTime e x)‖ ≤ 3 + ‖(1:M)‖ := by
    have h := norm_sub_norm_le ((n:ℝ)⁻¹ • B.G (rawTime e x)) (1:M)
    rw [← dist_eq_norm] at h
    unfold radius at hx
    linarith
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn'),
    inv_mul_le_iff₀ hn',mul_comm (n:ℝ)] at ht
  have hb : ‖rawTime e x‖ ≤ (B.L:ℝ)*n := by
    conv_lhs => rw [← B.inv (rawTime e x)]
    exact (B.F.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right B.scale.le hn'.le))
  refine ball_to_centred e fun i => ?_
  rw [Nat.cast_mul,← Real.norm_eq_abs]
  exact (norm_le_pi_norm (rawTime e x) i).trans hb

theorem mem_points (hn : 0 < n) (hr : r ≤ 3) (x : 𝓞 K) :
    x ∈ B.points n r ↔ B.radius n (rawTime e x) < r := by
  rw [points,Finset.mem_filter]
  exact and_iff_right_of_imp fun hx => B.enclose hn (hx.trans_le hr)

theorem mem_arch (hn : 0 < n) (hr : r ≤ 3) (x : 𝓞 K) :
    x ∈ B.points n r ↔ (n:ℝ)⁻¹ • arch K x ∈ ball (1:M) r := by
  rw [B.mem_points hn hr,radius,B.int,mem_ball]

theorem step (n H : ℕ) {x y : V} (hxy : ‖y-x‖ ≤ H) :
    B.radius n y ≤ B.radius n x + B.width n H := by
  have hc : ‖B.G (y-x)‖ ≤ B.c * H := (B.G.le_opNorm _).trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) hxy (norm_nonneg _) B.c_pos.le)
  unfold radius
  refine (dist_triangle _ ((n:ℝ)⁻¹ • B.G x) _).trans ?_
  rw [dist_eq_norm,← smul_sub,← map_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),← div_eq_inv_mul,add_comm]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hc (by positivity))

theorem box_norm {x : 𝓞 K} (hx : x ∈ centredBox e H) : ‖rawTime e x‖ ≤ H := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h := (mem_centredBox e H x).mp hx i
  rw [Nat.floor_natCast] at h
  change ‖(e x i : ℝ)‖ ≤ _
  rw [Real.norm_eq_abs]
  exact_mod_cast (show |e x i| ≤ (H:ℤ) by rw [abs_le]; omega)

theorem plus (n : ℕ) (x : 𝓞 K) {y : 𝓞 K} (hy : y ∈ centredBox e H) :
    B.radius n (rawTime e (x+y)) ≤ B.radius n (rawTime e x) + B.width n H := by
  apply B.step
  rw [map_add,add_sub_cancel_left]
  exact box_norm hy

theorem minus (n : ℕ) (x : 𝓞 K) {y : 𝓞 K} (hy : y ∈ centredBox e H) :
    B.radius n (rawTime e (x-y)) ≤ B.radius n (rawTime e x) + B.width n H := by
  apply B.step
  rw [map_sub,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact box_norm hy

end Frame
end BallSieve
end SarnakK.PrimeClasses.Kai
